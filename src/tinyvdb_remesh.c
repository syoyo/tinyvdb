/* Copyright (c) 2026 Syoyo Fujita and TinyVDB authors
   SPDX-License-Identifier: Apache-2.0
 *
 * OpenVDB-style remeshing on the sparse float tree:
 *   triangle mesh -> tvdb_mesh_to_level_set (exact closest-face distances,
 *   winding-number signs) -> dual iso-surface extraction.
 *
 * Extraction modes:
 *   - TVDB_REMESH_EXTRACT_DMC1: existing shell-pinned sparse DMC-1 quads.
 *   - TVDB_REMESH_EXTRACT_CLASSIC_MC: existing sparse classic marching cubes.
 *   - TVDB_REMESH_EXTRACT_OPENVDB_DUAL: port of OpenVDB VolumeToMesh
 *     (uniform/adaptive dual mesh, edge-group vertices, quads+triangles,
 *     normal-dot cell merging and optional triangle relaxation). Tables in
 *     tinyvdb_vtm_tables.inc are from OpenVDB (Apache-2.0).
 */
#include "tinyvdb_remesh.h"

#include <float.h>
#include <limits.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "tinyvdb_tree_internal.h"
#include "tinyvdb_vtm_tables.inc"

#define VTM_INSIDE 0x100
#define VTM_XEDGE 0x200
#define VTM_YEDGE 0x400
#define VTM_ZEDGE 0x800

static tvdb_status_t remesh_error(tvdb_error_t *err, tvdb_status_t status,
                                  const char *msg) {
  return tvdb_tree_error(err, status, msg);
}

void tvdb_polygon_mesh_init(tvdb_polygon_mesh_t *m) {
  if (m) memset(m, 0, sizeof(*m));
}

void tvdb_polygon_mesh_free(tvdb_polygon_mesh_t *m) {
  if (!m) return;
  free(m->vertices);
  free(m->quads);
  free(m->triangles);
  memset(m, 0, sizeof(*m));
}

void tvdb_remesh_options_default(tvdb_remesh_options_t *o) {
  if (!o) return;
  memset(o, 0, sizeof(*o));
  o->voxel_size = 0.05f;
  o->exterior_width = 0.0f; /* 3 * voxel_size */
  o->interior_width = 0.0f; /* 3 * voxel_size */
  o->isovalue = 0.0f;
  o->adaptivity = 0.0;
  o->relax_disoriented_triangles = true;
  o->sign = TVDB_LEVEL_SET_SIGN_WINDING_FAST;
  o->extraction = TVDB_REMESH_EXTRACT_DMC1;
}

/* ---- small dynamic arrays for the local polygon mesh ---- */
static int poly_reserve_vertices(tvdb_polygon_mesh_t *m, size_t n) {
  if (n <= m->vertex_capacity) return 1;
  size_t cap = m->vertex_capacity ? m->vertex_capacity : 64;
  while (cap < n) cap *= 2;
  tvdb_vec3f *p = (tvdb_vec3f *)realloc(m->vertices, cap * sizeof(*p));
  if (!p) return 0;
  m->vertices = p;
  m->vertex_capacity = cap;
  return 1;
}
static int poly_reserve_quads(tvdb_polygon_mesh_t *m, size_t n) {
  if (n <= m->quad_capacity) return 1;
  size_t cap = m->quad_capacity ? m->quad_capacity : 64;
  while (cap < n) cap *= 2;
  tvdb_quad *p = (tvdb_quad *)realloc(m->quads, cap * sizeof(*p));
  if (!p) return 0;
  m->quads = p;
  m->quad_capacity = cap;
  return 1;
}
static int poly_add_quad(tvdb_polygon_mesh_t *m, tvdb_quad q) {
  if (!poly_reserve_quads(m, m->quad_count + 1)) return 0;
  m->quads[m->quad_count++] = q;
  return 1;
}
static int poly_reserve_tris(tvdb_polygon_mesh_t *m, size_t n) {
  if (n <= m->triangle_capacity) return 1;
  size_t cap = m->triangle_capacity ? m->triangle_capacity : 64;
  while (cap < n) cap *= 2;
  tvdb_triangle *p = (tvdb_triangle *)realloc(m->triangles, cap * sizeof(*p));
  if (!p) return 0;
  m->triangles = p;
  m->triangle_capacity = cap;
  return 1;
}
static int poly_add_tri(tvdb_polygon_mesh_t *m, tvdb_triangle t) {
  if (!poly_reserve_tris(m, m->triangle_count + 1)) return 0;
  m->triangles[m->triangle_count++] = t;
  return 1;
}

/* ---------------- OpenVDB VolumeToMesh dual mesher ---------------- */

/* OpenVDB corner order: 0:(x,y,z) 1:(x+1,y,z) 2:(x+1,y,z+1)
 * 3:(x,y,z+1) 4:(x,y+1,z) 5:(x+1,y+1,z) 6:(x+1,y+1,z+1) 7:(x,y+1,z+1). */
static const int vtm_crn[8][3] = {{0, 0, 0}, {1, 0, 0}, {1, 0, 1}, {0, 0, 1},
                                   {0, 1, 0}, {1, 1, 0}, {1, 1, 1}, {0, 1, 1}};

/* The 12 cube edges in OpenVDB's edge-group numbering (1..12); index 0 is
 * unused so the table column matches the edge id. */
static const int vtm_edge[13][2] = {
    {0, 0}, {0, 1}, {1, 2}, {3, 2}, {0, 3}, {4, 5}, {5, 6},
    {7, 6}, {4, 7}, {0, 4}, {1, 5}, {2, 6}, {3, 7}};

typedef struct {
  int32_t c[3];
  float v[8];
  unsigned char signs;
  uint16_t eflags;
  uint32_t vbase;
  int32_t region; /* -1 unmerged */
  float grad[3];
  unsigned char has_grad;
  unsigned char protected_cell; /* 2x2 block masked */
} vtm_cell;

typedef struct {
  int32_t c[3];
  uint32_t idx_plus1;
} vtm_cell_slot;

typedef struct {
  int32_t c[3];
  uint8_t used;
} vtm_key_slot;

typedef struct {
  vtm_key_slot *slots;
  size_t cap, count;
} vtm_keyset;

static uint64_t vtm_hash3(const int32_t c[3]) {
  uint64_t h = (uint64_t)(uint32_t)c[0] * UINT64_C(0x9E3779B97F4A7C15) ^
               (uint64_t)(uint32_t)c[1] * UINT64_C(0xC2B2AE3D27D4EB4F) ^
               (uint64_t)(uint32_t)c[2] * UINT64_C(0x165667B19E3779F9);
  h ^= h >> 29;
  return h;
}

static vtm_cell_slot *vtm_find_slot(vtm_cell_slot *tab, size_t mask,
                                    const int32_t c[3]) {
  size_t at = (size_t)vtm_hash3(c) & mask;
  for (;;) {
    if (!tab[at].idx_plus1) return NULL;
    if (tab[at].c[0] == c[0] && tab[at].c[1] == c[1] && tab[at].c[2] == c[2])
      return &tab[at];
    at = (at + 1) & mask;
  }
}
static void vtm_insert_slot(vtm_cell_slot *tab, size_t mask, const int32_t c[3],
                            uint32_t idx) {
  size_t at = (size_t)vtm_hash3(c) & mask;
  while (tab[at].idx_plus1) at = (at + 1) & mask;
  tab[at].c[0] = c[0];
  tab[at].c[1] = c[1];
  tab[at].c[2] = c[2];
  tab[at].idx_plus1 = idx + 1;
}

static int keyset_init(vtm_keyset *s, size_t expected) {
  size_t cap = 16;
  while (cap < expected * 2) cap *= 2;
  s->slots = (vtm_key_slot *)calloc(cap, sizeof(vtm_key_slot));
  s->cap = cap;
  s->count = 0;
  return s->slots != NULL;
}
static void keyset_free(vtm_keyset *s) {
  free(s->slots);
  memset(s, 0, sizeof(*s));
}
static int keyset_has(const vtm_keyset *s, const int32_t c[3]) {
  if (!s->slots) return 0;
  size_t at = (size_t)vtm_hash3(c) & (s->cap - 1);
  for (;;) {
    if (!s->slots[at].used) return 0;
    if (s->slots[at].c[0] == c[0] && s->slots[at].c[1] == c[1] &&
        s->slots[at].c[2] == c[2])
      return 1;
    at = (at + 1) & (s->cap - 1);
  }
}
static int keyset_add(vtm_keyset *s, const int32_t c[3]) {
  if ((s->count + 1) * 2 > s->cap) return 0;
  size_t at = (size_t)vtm_hash3(c) & (s->cap - 1);
  for (;;) {
    if (!s->slots[at].used) {
      s->slots[at].used = 1;
      s->slots[at].c[0] = c[0];
      s->slots[at].c[1] = c[1];
      s->slots[at].c[2] = c[2];
      s->count++;
      return 1;
    }
    if (s->slots[at].c[0] == c[0] && s->slots[at].c[1] == c[1] &&
        s->slots[at].c[2] == c[2])
      return 1;
    at = (at + 1) & (s->cap - 1);
  }
}

static float vtm_sample(tvdb_tree_accessor *acc, const int32_t c[3]) {
  return tvdb_tree_accessor_get(acc, c, NULL);
}

static unsigned char vtm_raw_signs(tvdb_tree_accessor *acc, const int32_t cell[3],
                                   float iso, float *values) {
  unsigned char s = 0;
  int32_t q[3];
  for (int i = 0; i < 8; ++i) {
    q[0] = cell[0] + vtm_crn[i][0];
    q[1] = cell[1] + vtm_crn[i][1];
    q[2] = cell[2] + vtm_crn[i][2];
    float v = vtm_sample(acc, q);
    if (values) values[i] = v;
    if (v < iso) s |= (unsigned char)(1u << i);
  }
  return s;
}

/* OpenVDB correctCellSigns: make adjacent ambiguous faces agree. */
static unsigned char vtm_correct_signs(tvdb_tree_accessor *acc,
                                       const int32_t c[3], float iso,
                                       unsigned char s) {
  unsigned char face = tvdb_vtm_ambiguous_face[s];
  if (!face) return s;
  int32_t q[3] = {c[0], c[1], c[2]};
  unsigned char want = 0;
  switch (face) {
    case 1: q[2] -= 1; want = 3; break;
    case 2: q[0] += 1; want = 4; break;
    case 3: q[2] += 1; want = 1; break;
    case 4: q[0] -= 1; want = 2; break;
    case 5: q[1] -= 1; want = 6; break;
    case 6: q[1] += 1; want = 5; break;
    default: return s;
  }
  unsigned char ns = vtm_raw_signs(acc, q, iso, NULL);
  if (tvdb_vtm_ambiguous_face[ns] == want) s ^= 0xFFu;
  return s;
}

/* One point per edge group: average of the interpolated crossings of the
 * cube edges belonging to `group` (OpenVDB computePoint). */
static int vtm_cell_point(const vtm_cell *cell, unsigned char group, float iso,
                          double out[3]) {
  double sum[3] = {0, 0, 0};
  int n = 0;
  for (int e = 1; e <= 12; ++e) {
    if (tvdb_vtm_edge_group[cell->signs][e] != group) continue;
    int a = vtm_edge[e][0], b = vtm_edge[e][1];
    double va = cell->v[a], vb = cell->v[b];
    double t = (va != vb) ? ((double)iso - va) / (vb - va) : 0.5;
    if (t < 0) t = 0;
    if (t > 1) t = 1;
    for (int d = 0; d < 3; ++d) {
      double ca = (double)vtm_crn[a][d], cb = (double)vtm_crn[b][d];
      sum[d] += ca + t * (cb - ca);
    }
    n++;
  }
  if (!n) {
    out[0] = out[1] = out[2] = 0.5;
    return 0;
  }
  out[0] = sum[0] / n;
  out[1] = sum[1] / n;
  out[2] = sum[2] / n;
  return 1;
}

static int vtm_world(double m[4][4], const double q[3], tvdb_vec3f *out) {
  double w[3];
  for (int d = 0; d < 3; ++d) {
    w[d] = m[d][0] * q[0] + m[d][1] * q[1] + m[d][2] * q[2] + m[d][3];
    if (!isfinite(w[d]) || fabs(w[d]) > FLT_MAX) return 0;
  }
  out->x = (float)w[0];
  out->y = (float)w[1];
  out->z = (float)w[2];
  return 1;
}

static void vtm_gradient(tvdb_tree_accessor *acc, const int32_t c[3], float g[3]) {
  int32_t q[3] = {c[0], c[1], c[2]};
  for (int d = 0; d < 3; ++d) {
    q[d] += 1;
    float vp = vtm_sample(acc, q);
    q[d] -= 2;
    float vm = vtm_sample(acc, q);
    q[d] += 1;
    g[d] = 0.5f * (vp - vm);
  }
  float len = sqrtf(g[0] * g[0] + g[1] * g[1] + g[2] * g[2]);
  if (len > 0) {
    g[0] /= len;
    g[1] /= len;
    g[2] /= len;
  }
}

/* OpenVDB isNonManifold: sign configuration of a dim^3 block is topologically
 * safe to merge (checks corners, edge/face/cell-center samples). */
static int vtm_is_non_manifold(tvdb_tree_accessor *acc, const int32_t origin[3],
                               float iso, int dim) {
  int h = dim / 2;
  int32_t q[3];
  int p[8];
  q[0] = origin[0]; q[1] = origin[1]; q[2] = origin[2]; p[0] = vtm_sample(acc, q) < iso;
  q[0] += dim; p[1] = vtm_sample(acc, q) < iso;
  q[2] += dim; p[2] = vtm_sample(acc, q) < iso;
  q[0] = origin[0]; p[3] = vtm_sample(acc, q) < iso;
  q[1] += dim; q[2] = origin[2]; p[4] = vtm_sample(acc, q) < iso;
  q[0] += dim; p[5] = vtm_sample(acc, q) < iso;
  q[2] += dim; p[6] = vtm_sample(acc, q) < iso;
  q[0] = origin[0]; p[7] = vtm_sample(acc, q) < iso;
  unsigned signs = 0;
  for (int i = 0; i < 8; ++i)
    if (p[i]) signs |= 1u << i;
  if (!tvdb_vtm_adaptable[signs]) return 1;

  int i = origin[0], j = origin[1], k = origin[2];
  int ip = i + h, jp = j + h, kp = k + h;
  int ipp = i + dim, jpp = j + dim, kpp = k + dim;
  /* edges */
  const int e[12][3] = {{ip, j, k}, {ipp, j, kp}, {ip, j, kpp}, {i, j, kp},
                        {ip, jpp, k}, {ipp, jpp, kp}, {ip, jpp, kpp}, {i, jpp, kp},
                        {i, jp, k}, {ipp, jp, k}, {ipp, jp, kpp}, {i, jp, kpp}};
  const int ep[12][2] = {{0, 1}, {1, 2}, {2, 3}, {0, 3}, {4, 5}, {5, 6},
                         {6, 7}, {4, 7}, {0, 4}, {1, 5}, {2, 6}, {3, 7}};
  for (int t = 0; t < 12; ++t) {
    q[0] = e[t][0]; q[1] = e[t][1]; q[2] = e[t][2];
    int m = vtm_sample(acc, q) < iso;
    if (p[ep[t][0]] != m && p[ep[t][1]] != m) return 1;
  }
  /* faces (face centers at half? OpenVDB samples at ip,jp,k not face center;
   * the helper is called with origin at block corner and samples midpoint) */
  const int f[6][3] = {{ip, jp, k}, {ipp, jp, kp}, {ip, jp, kpp},
                       {i, jp, kp}, {ip, j, kp}, {ip, jpp, kp}};
  const int fp[6][4] = {{0, 1, 4, 5}, {1, 2, 5, 6}, {2, 3, 6, 7},
                        {0, 3, 4, 7}, {0, 1, 2, 3}, {4, 5, 6, 7}};
  for (int t = 0; t < 6; ++t) {
    q[0] = f[t][0]; q[1] = f[t][1]; q[2] = f[t][2];
    int m = vtm_sample(acc, q) < iso;
    if (p[fp[t][0]] != m && p[fp[t][1]] != m && p[fp[t][2]] != m &&
        p[fp[t][3]] != m)
      return 1;
  }
  q[0] = ip; q[1] = jp; q[2] = kp;
  int m = vtm_sample(acc, q) < iso;
  if (p[0] != m && p[1] != m && p[2] != m && p[3] != m && p[4] != m &&
      p[5] != m && p[6] != m && p[7] != m)
    return 1;
  return 0;
}

/* OpenVDB isMergeable: all active normals in a dim^3 block within the
 * normal-dot threshold: reject when (1 - n_i . n_j) > adaptivity. */
static int vtm_is_mergeable(const vtm_cell *cells, const vtm_cell_slot *table,
                            size_t mask, const int32_t origin[3], int dim,
                            double adaptivity) {
  if (adaptivity < 1e-6) return 0;
  float norms[512][3];
  int n = 0;
  for (int dz = 0; dz < dim; ++dz)
    for (int dy = 0; dy < dim; ++dy)
      for (int dx = 0; dx < dim; ++dx) {
        int32_t c[3] = {origin[0] + dx, origin[1] + dy, origin[2] + dz};
        const vtm_cell_slot *s = vtm_find_slot((vtm_cell_slot *)table, mask, c);
        if (!s) continue;
        const vtm_cell *cell = &cells[s->idx_plus1 - 1];
        if (!cell->has_grad) continue;
        if (n < 512) {
          norms[n][0] = cell->grad[0];
          norms[n][1] = cell->grad[1];
          norms[n][2] = cell->grad[2];
          n++;
        }
      }
  for (int i = 0; i < n; ++i)
    for (int j = 0; j < n; ++j) {
      float dot = norms[i][0] * norms[j][0] + norms[i][1] * norms[j][1] +
                  norms[i][2] * norms[j][2];
      if ((double)(1.0f - dot) > adaptivity) return 0;
    }
  return 1;
}

static int vtm_add_prim_adaptive(tvdb_polygon_mesh_t *out, const uint32_t ids[4],
                                 int reverse) {
  int d0 = ids[0] != ids[1] && ids[0] != ids[2] && ids[0] != ids[3] &&
           ids[1] != ids[2] && ids[1] != ids[3] && ids[2] != ids[3];
  if (d0) {
    tvdb_quad q = reverse ? (tvdb_quad){ids[3], ids[2], ids[1], ids[0]}
                          : (tvdb_quad){ids[0], ids[1], ids[2], ids[3]};
    return poly_add_quad(out, q);
  }
  uint32_t a = 0, b = 0, c = 0;
  int have = 0;
  if (ids[0] == ids[3] && ids[1] != ids[2] && ids[1] != ids[0] && ids[2] != ids[0]) {
    a = ids[0]; b = ids[1]; c = ids[2]; have = 1;
  } else if (ids[1] == ids[2] && ids[0] != ids[3] && ids[0] != ids[1] && ids[3] != ids[1]) {
    a = ids[0]; b = ids[1]; c = ids[3]; have = 1;
  } else if (ids[0] == ids[1] && ids[2] != ids[3] && ids[2] != ids[0] && ids[3] != ids[0]) {
    a = ids[0]; b = ids[2]; c = ids[3]; have = 1;
  } else if (ids[2] == ids[3] && ids[0] != ids[1] && ids[0] != ids[2] && ids[1] != ids[2]) {
    a = ids[0]; b = ids[1]; c = ids[2]; have = 1;
  }
  if (!have) return 1; /* dropped */
  tvdb_triangle t = reverse ? (tvdb_triangle){c, b, a} : (tvdb_triangle){a, b, c};
  return poly_add_tri(out, t);
}

static tvdb_status_t vtm_extract_openvdb_dual(const tvdb_grid_t *grid, float iso,
                                              const tvdb_remesh_options_t *opt,
                                              tvdb_polygon_mesh_t *out,
                                              tvdb_remesh_result_t *res,
                                              tvdb_error_t *err) {
  tvdb_tree_diagnostics_t d;
  tvdb_status_t st = tvdb_grid_diagnose(grid, TVDB_TREE_DIAG_GENERIC, 0, 0, &d, err);
  if (st != TVDB_OK) return st;
  if (!d.valid || !d.has_active_bbox)
    return remesh_error(err, TVDB_ERROR_INVALID_DATA, "invalid remesh grid");
  int32_t lo[3], hi[3];
  for (int a = 0; a < 3; ++a) {
    int64_t l = d.active_min[a] - 2, h = d.active_max[a] + 1;
    if (l < INT32_MIN + 2 || h > INT32_MAX - 2 || h < l)
      return remesh_error(err, TVDB_ERROR_INVALID_ARGUMENT, "remesh scan overflow");
    lo[a] = (int32_t)l;
    hi[a] = (int32_t)h;
  }
  size_t limit = opt->max_cells ? opt->max_cells : 1000000;
  if (limit > (SIZE_MAX - 4096) / 32)
    return remesh_error(err, TVDB_ERROR_INVALID_ARGUMENT, "remesh cell budget overflow");
  size_t scan_limit = limit * 32 + 4096;
  uint64_t span = 1;
  for (int a = 0; a < 3; ++a) {
    uint64_t n = (uint64_t)(hi[a] - lo[a] + 1);
    if (span > UINT64_MAX / n || span * n > scan_limit)
      return remesh_error(err, TVDB_ERROR_INVALID_ARGUMENT,
                          "remesh scan budget exceeded");
    span *= n;
  }
  double matrix[4][4];
  if (!tvdb_tree_matrix(&grid->transform, matrix))
    return remesh_error(err, TVDB_ERROR_INVALID_DATA, "invalid remesh transform");
  tvdb_tree_index index = {0};
  st = tvdb_tree_index_create(grid, 1, &index, err);
  if (st != TVDB_OK) return st;
  tvdb_tree_accessor acc;
  tvdb_tree_accessor_init(&acc, &index);

  vtm_cell *cells = NULL;
  size_t ncells = 0, ccap = 0;
  vtm_cell_slot *table = NULL;
  size_t tmask = 0;
  vtm_keyset protected = {0};
  int32_t *region_cell_head = NULL;
  int32_t *region_cell_next = NULL;
  size_t nregions = 0;
  tvdb_polygon_mesh_t local;
  tvdb_polygon_mesh_init(&local);
  int adaptive = opt->adaptivity > 1e-7;

  /* Pass 1: collect crossed cells. */
  for (int32_t z = lo[2]; z <= hi[2] && st == TVDB_OK; ++z)
    for (int32_t y = lo[1]; y <= hi[1] && st == TVDB_OK; ++y)
      for (int32_t x = lo[0]; x <= hi[0]; ++x) {
        int32_t c[3] = {x, y, z};
        float vals[8];
        unsigned char raw = vtm_raw_signs(&acc, c, iso, vals);
        if (raw == 0 || raw == 0xFF) continue;
        if (ncells == ccap) {
          size_t ncap = ccap ? ccap * 2 : 256;
          vtm_cell *p = (vtm_cell *)realloc(cells, ncap * sizeof(*p));
          if (!p) { st = remesh_error(err, TVDB_ERROR_OUT_OF_MEMORY, "remesh OOM"); break; }
          cells = p;
          ccap = ncap;
        }
        vtm_cell *cell = &cells[ncells];
        memset(cell, 0, sizeof(*cell));
        cell->c[0] = x; cell->c[1] = y; cell->c[2] = z;
        memcpy(cell->v, vals, sizeof(vals));
        cell->signs = vtm_correct_signs(&acc, c, iso, raw);
        int inside = cell->signs & 1;
        uint16_t flags = inside ? VTM_INSIDE : 0;
        if (inside != ((cell->signs >> 1) & 1)) flags |= VTM_XEDGE;
        if (inside != ((cell->signs >> 4) & 1)) flags |= VTM_YEDGE;
        if (inside != ((cell->signs >> 3) & 1)) flags |= VTM_ZEDGE;
        cell->eflags = flags;
        cell->region = -1;
        if (cell->signs == 0 || cell->signs == 0xFF) {
          /* corrected into trivial phase: retain entry but no points/edges */
          cell->eflags = 0;
        }
        ncells++;
      }
  if (st != TVDB_OK) goto done;

  /* Hash the cells. */
  {
    size_t cap = 16;
    while (cap < ncells * 2) cap *= 2;
    table = (vtm_cell_slot *)calloc(cap, sizeof(*table));
    if (!table) { st = remesh_error(err, TVDB_ERROR_OUT_OF_MEMORY, "remesh OOM"); goto done; }
    tmask = cap - 1;
    for (size_t i = 0; i < ncells; ++i)
      vtm_insert_slot(table, tmask, cells[i].c, (uint32_t)i);
  }

  if (adaptive && !keyset_init(&protected, ncells * 4 + 64)) {
    st = remesh_error(err, TVDB_ERROR_OUT_OF_MEMORY, "remesh OOM");
    goto done;
  }

  if (adaptive) {
    /* Mask off non-adaptable/ambiguous cells and edge-adjacent holes. */
    for (size_t i = 0; i < ncells; ++i) {
      vtm_cell *cell = &cells[i];
      unsigned char signs = cell->signs;
      int prot = !tvdb_vtm_adaptable[signs] || tvdb_vtm_edge_group[signs][0] > 1;
      if (!prot && (cell->eflags & (VTM_XEDGE | VTM_YEDGE | VTM_ZEDGE))) {
        int32_t q[3] = {cell->c[0], cell->c[1], cell->c[2]};
        if (!vtm_find_slot(table, tmask, q)) prot = 1;
        if (!prot && (cell->eflags & VTM_XEDGE)) {
          q[1] -= 1; if (!vtm_find_slot(table, tmask, q)) prot = 1;
          q[2] -= 1; if (!prot && !vtm_find_slot(table, tmask, q)) prot = 1;
          q[1] += 1; if (!prot && !vtm_find_slot(table, tmask, q)) prot = 1;
          q[2] += 1;
        }
        if (!prot && (cell->eflags & VTM_YEDGE)) {
          q[2] -= 1; if (!vtm_find_slot(table, tmask, q)) prot = 1;
          q[0] -= 1; if (!prot && !vtm_find_slot(table, tmask, q)) prot = 1;
          q[2] += 1; if (!prot && !vtm_find_slot(table, tmask, q)) prot = 1;
          q[0] += 1;
        }
        if (!prot && (cell->eflags & VTM_ZEDGE)) {
          q[1] -= 1; if (!vtm_find_slot(table, tmask, q)) prot = 1;
          q[0] -= 1; if (!prot && !vtm_find_slot(table, tmask, q)) prot = 1;
          q[1] += 1; if (!prot && !vtm_find_slot(table, tmask, q)) prot = 1;
          q[0] += 1;
        }
      }
      if (prot) {
        int32_t b[3] = {cell->c[0] & ~1, cell->c[1] & ~1, cell->c[2] & ~1};
        if (!keyset_add(&protected, b)) {
          st = remesh_error(err, TVDB_ERROR_OUT_OF_MEMORY, "remesh OOM");
          goto done;
        }
      }
    }
    /* Mask off topologically ambiguous 2x2x2 blocks. */
    int32_t b0[3];
    b0[0] = (lo[0] >= 0 ? lo[0] : lo[0] - 1) & ~1;
    b0[1] = (lo[1] >= 0 ? lo[1] : lo[1] - 1) & ~1;
    b0[2] = (lo[2] >= 0 ? lo[2] : lo[2] - 1) & ~1;
    for (int32_t bz = b0[2]; bz <= hi[2]; bz += 2)
      for (int32_t by = b0[1]; by <= hi[1]; by += 2)
        for (int32_t bx = b0[0]; bx <= hi[0]; bx += 2) {
          int32_t o[3] = {bx, by, bz};
          if (keyset_has(&protected, o)) continue;
          if (vtm_is_non_manifold(&acc, o, iso, 2)) {
            if (!keyset_add(&protected, o)) {
              st = remesh_error(err, TVDB_ERROR_OUT_OF_MEMORY, "remesh OOM");
              goto done;
            }
          }
        }
    /* Compute gradients for cells whose 2x2x2 block is not masked. */
    for (size_t i = 0; i < ncells; ++i) {
      vtm_cell *cell = &cells[i];
      int32_t b[3] = {cell->c[0] & ~1, cell->c[1] & ~1, cell->c[2] & ~1};
      if (keyset_has(&protected, b)) continue;
      vtm_gradient(&acc, cell->c, cell->grad);
      cell->has_grad = 1;
    }
    /* Hierarchical normal-dot region merging: dim = 2, 4, 8. */
    size_t region_cap = 0;
    for (int dim = 2; dim <= 8; dim <<= 1) {
      int32_t o0[3];
      for (int a = 0; a < 3; ++a) {
        int64_t l = lo[a];
        int64_t r = l % dim;
        if (r < 0) r += dim;
        o0[a] = (int32_t)(l - r);
      }
      for (int32_t bz = o0[2]; bz <= hi[2]; bz += dim)
        for (int32_t by = o0[1]; by <= hi[1]; by += dim)
          for (int32_t bx = o0[0]; bx <= hi[0]; bx += dim) {
            int32_t o[3] = {bx, by, bz};
            if (keyset_has(&protected, o)) continue;
            if (vtm_is_non_manifold(&acc, o, iso, dim)) {
              if (!keyset_add(&protected, o)) {
                st = remesh_error(err, TVDB_ERROR_OUT_OF_MEMORY, "remesh OOM");
                goto done;
              }
              continue;
            }
            if (opt->adaptivity < 1.0 - 1e-7 &&
                !vtm_is_mergeable(cells, table, tmask, o, dim, opt->adaptivity)) {
              if (!keyset_add(&protected, o)) {
                st = remesh_error(err, TVDB_ERROR_OUT_OF_MEMORY, "remesh OOM");
                goto done;
              }
              continue;
            }
            /* merge all crossed cells in this block */
            int any = 0;
            for (int dz = 0; dz < dim; ++dz)
              for (int dy = 0; dy < dim; ++dy)
                for (int dx = 0; dx < dim; ++dx) {
                  int32_t c[3] = {bx + dx, by + dy, bz + dz};
                  const vtm_cell_slot *s = vtm_find_slot(table, tmask, c);
                  if (!s) continue;
                  if (!any) any = 1;
                  cells[s->idx_plus1 - 1].region = (int32_t)nregions;
                }
            if (any) {
              if (nregions == region_cap) {
                size_t ncap = region_cap ? region_cap * 2 : 64;
                int32_t *p = (int32_t *)realloc(region_cell_head, ncap * sizeof(*p));
                if (!p) { st = remesh_error(err, TVDB_ERROR_OUT_OF_MEMORY, "remesh OOM"); goto done; }
                region_cell_head = p;
                region_cap = ncap;
              }
              region_cell_head[nregions++] = -1;
            }
          }
    }
    /* Hierarchical merging overwrites finer region ids with coarser ones;
     * drop ids no longer referenced by any cell so no uninitialized region
     * vertices are emitted. */
    {
      int32_t *remap = (int32_t *)malloc((nregions ? nregions : 1) * sizeof(int32_t));
      if (!remap) {
        st = remesh_error(err, TVDB_ERROR_OUT_OF_MEMORY, "remesh OOM");
        goto done;
      }
      for (size_t r = 0; r < nregions; ++r) remap[r] = -1;
      size_t new_n = 0;
      for (size_t i = 0; i < ncells; ++i) {
        int32_t r = cells[i].region;
        if (r < 0) continue;
        if (remap[r] < 0) remap[r] = (int32_t)new_n++;
        cells[i].region = remap[r];
      }
      nregions = new_n;
      free(remap);
    }
    /* Region vertex position: average of each member cell's first edge-group
     * point (OpenVDB ComputePoints "collapsed region points"). */
    region_cell_next = (int32_t *)malloc((ncells ? ncells : 1) * sizeof(int32_t));
    if (!region_cell_next || !region_cell_head) {
      if (nregions) {
        free(region_cell_next);
        region_cell_next = NULL;
        st = remesh_error(err, TVDB_ERROR_OUT_OF_MEMORY, "remesh OOM");
        goto done;
      }
    }
    if (region_cell_next && region_cell_head) {
      for (size_t i = 0; i < ncells; ++i) {
        int32_t r = cells[i].region;
        if (r < 0) continue;
        region_cell_next[i] = region_cell_head[r];
        region_cell_head[r] = (int32_t)i;
      }
    }
  }

  /* Assign vertex indices: unmerged per-cell edge-group points first (cell
   * raster order), then merged region vertices. */
  size_t total_v = 0;
  for (size_t i = 0; i < ncells; ++i) {
    vtm_cell *cell = &cells[i];
    if (cell->region >= 0) continue;
    size_t cnt = tvdb_vtm_edge_group[cell->signs][0];
    if (total_v + cnt > UINT32_MAX) {
      st = remesh_error(err, TVDB_ERROR_INVALID_ARGUMENT, "remesh vertex overflow");
      goto done;
    }
    cell->vbase = (uint32_t)total_v;
    total_v += cnt;
  }
  size_t region_base = total_v;
  if (region_base + nregions > UINT32_MAX) {
    st = remesh_error(err, TVDB_ERROR_INVALID_ARGUMENT, "remesh vertex overflow");
    goto done;
  }
  total_v += nregions;
  if (!poly_reserve_vertices(&local, total_v)) {
    st = remesh_error(err, TVDB_ERROR_OUT_OF_MEMORY, "remesh OOM");
    goto done;
  }
  local.vertex_count = total_v;
  /* Fill unmerged points. */
  for (size_t i = 0; i < ncells; ++i) {
    vtm_cell *cell = &cells[i];
    size_t cnt = tvdb_vtm_edge_group[cell->signs][0];
    if (cell->region >= 0 || cnt == 0) continue;
    for (size_t g = 1; g <= cnt; ++g) {
      double pt[3];
      vtm_cell_point(cell, (unsigned char)g, iso, pt);
      double q[3] = {cell->c[0] + pt[0], cell->c[1] + pt[1], cell->c[2] + pt[2]};
      tvdb_vec3f w;
      if (!vtm_world(matrix, q, &w)) {
        st = remesh_error(err, TVDB_ERROR_INVALID_DATA, "remesh world coordinate overflow");
        goto done;
      }
      local.vertices[cell->vbase + g - 1] = w;
    }
  }
  /* Fill merged region vertices. */
  for (size_t r = 0; r < nregions; ++r) {
    double avg[3] = {0, 0, 0};
    size_t count = 0;
    for (int32_t ci = region_cell_head ? region_cell_head[r] : -1; ci >= 0;
         ci = region_cell_next[ci]) {
      vtm_cell *cell = &cells[ci];
      double pt[3];
      vtm_cell_point(cell, 1, iso, pt);
      avg[0] += (double)cell->c[0] + pt[0];
      avg[1] += (double)cell->c[1] + pt[1];
      avg[2] += (double)cell->c[2] + pt[2];
      count++;
    }
    if (count == 0) continue;
    for (int d = 0; d < 3; ++d) avg[d] /= (double)count;
    tvdb_vec3f w;
    if (!vtm_world(matrix, avg, &w)) {
      st = remesh_error(err, TVDB_ERROR_INVALID_DATA, "remesh world coordinate overflow");
      goto done;
    }
    local.vertices[region_base + r] = w;
  }
  /* Merged cells base = region vertex. */
  for (size_t i = 0; i < ncells; ++i) {
    vtm_cell *cell = &cells[i];
    if (cell->region >= 0) cell->vbase = (uint32_t)(region_base + (size_t)cell->region);
  }

  /* Polygon construction (OpenVDB constructPolygons). */
  for (size_t i = 0; i < ncells; ++i) {
    const vtm_cell *cell = &cells[i];
    uint16_t flags = cell->eflags;
    if (!(flags & (VTM_XEDGE | VTM_YEDGE | VTM_ZEDGE))) continue;
    int is_inside = (flags & VTM_INSIDE) ? 1 : 0;
    uint32_t qids[4];
#define VTM_POINT(cellp, col, outv)                                        \
    do {                                                                   \
      const vtm_cell *cp_ = (cellp);                                       \
      if (!cp_) { outv = UINT32_MAX; break; }                              \
      if (cp_->region >= 0) {                                              \
        outv = cp_->vbase;                                                 \
      } else {                                                             \
        unsigned g_ = tvdb_vtm_edge_group[cp_->signs][(col)];              \
        if (!g_) { outv = UINT32_MAX; break; }                             \
        outv = cp_->vbase + g_ - 1;                                        \
      }                                                                    \
    } while (0)
#define VTM_LOOKUP(c, outcell)                                              \
    do {                                                                    \
      int32_t k_[3] = {(c)[0], (c)[1], (c)[2]};                             \
      if (k_[0] < lo[0] || k_[0] > hi[0] || k_[1] < lo[1] ||             \
          k_[1] > hi[1] || k_[2] < lo[2] || k_[2] > hi[2]) {             \
        outcell = NULL;                                                     \
      } else {                                                              \
        const vtm_cell_slot *s_ = vtm_find_slot(table, tmask, k_);          \
        outcell = s_ ? &cells[s_->idx_plus1 - 1] : NULL;                    \
      }                                                                     \
    } while (0)
    if (flags & VTM_XEDGE) {
      int32_t c1[3] = {cell->c[0], cell->c[1] - 1, cell->c[2]};
      int32_t c2[3] = {cell->c[0], cell->c[1] - 1, cell->c[2] - 1};
      int32_t c3[3] = {cell->c[0], cell->c[1], cell->c[2] - 1};
      const vtm_cell *n1, *n2, *n3;
      VTM_LOOKUP(c1, n1); VTM_LOOKUP(c2, n2); VTM_LOOKUP(c3, n3);
      VTM_POINT(cell, 1, qids[0]); VTM_POINT(n1, 5, qids[1]);
      VTM_POINT(n2, 7, qids[2]); VTM_POINT(n3, 3, qids[3]);
      if (n1 && n2 && n3 && qids[0] != UINT32_MAX && qids[1] != UINT32_MAX &&
          qids[2] != UINT32_MAX && qids[3] != UINT32_MAX) {
        int rc = adaptive ? vtm_add_prim_adaptive(&local, qids, is_inside)
                          : poly_add_quad(&local, is_inside
                                ? (tvdb_quad){qids[3], qids[2], qids[1], qids[0]}
                                : (tvdb_quad){qids[0], qids[1], qids[2], qids[3]});
        if (!rc) { st = remesh_error(err, TVDB_ERROR_OUT_OF_MEMORY, "remesh OOM"); goto done; }
      }
    }
    if (flags & VTM_YEDGE) {
      int32_t c1[3] = {cell->c[0], cell->c[1], cell->c[2] - 1};
      int32_t c2[3] = {cell->c[0] - 1, cell->c[1], cell->c[2] - 1};
      int32_t c3[3] = {cell->c[0] - 1, cell->c[1], cell->c[2]};
      const vtm_cell *n1, *n2, *n3;
      VTM_LOOKUP(c1, n1); VTM_LOOKUP(c2, n2); VTM_LOOKUP(c3, n3);
      VTM_POINT(cell, 9, qids[0]); VTM_POINT(n1, 12, qids[1]);
      VTM_POINT(n2, 11, qids[2]); VTM_POINT(n3, 10, qids[3]);
      if (n1 && n2 && n3 && qids[0] != UINT32_MAX && qids[1] != UINT32_MAX &&
          qids[2] != UINT32_MAX && qids[3] != UINT32_MAX) {
        int rc = adaptive ? vtm_add_prim_adaptive(&local, qids, is_inside)
                          : poly_add_quad(&local, is_inside
                                ? (tvdb_quad){qids[3], qids[2], qids[1], qids[0]}
                                : (tvdb_quad){qids[0], qids[1], qids[2], qids[3]});
        if (!rc) { st = remesh_error(err, TVDB_ERROR_OUT_OF_MEMORY, "remesh OOM"); goto done; }
      }
    }
    if (flags & VTM_ZEDGE) {
      int32_t c1[3] = {cell->c[0], cell->c[1] - 1, cell->c[2]};
      int32_t c2[3] = {cell->c[0] - 1, cell->c[1] - 1, cell->c[2]};
      int32_t c3[3] = {cell->c[0] - 1, cell->c[1], cell->c[2]};
      const vtm_cell *n1, *n2, *n3;
      VTM_LOOKUP(c1, n1); VTM_LOOKUP(c2, n2); VTM_LOOKUP(c3, n3);
      VTM_POINT(cell, 4, qids[0]); VTM_POINT(n1, 8, qids[1]);
      VTM_POINT(n2, 6, qids[2]); VTM_POINT(n3, 2, qids[3]);
      if (n1 && n2 && n3 && qids[0] != UINT32_MAX && qids[1] != UINT32_MAX &&
          qids[2] != UINT32_MAX && qids[3] != UINT32_MAX) {
        int rev = !is_inside;
        int rc = adaptive ? vtm_add_prim_adaptive(&local, qids, rev)
                          : poly_add_quad(&local, rev
                                ? (tvdb_quad){qids[3], qids[2], qids[1], qids[0]}
                                : (tvdb_quad){qids[0], qids[1], qids[2], qids[3]});
        if (!rc) { st = remesh_error(err, TVDB_ERROR_OUT_OF_MEMORY, "remesh OOM"); goto done; }
      }
    }
#undef VTM_POINT
#undef VTM_LOOKUP
  }

  /* Optional adaptive relaxation of disoriented triangles (OpenVDB). */
  if (adaptive && opt->relax_disoriented_triangles && local.triangle_count > 0 &&
      local.vertex_count > 0) {
    uint8_t *mask = (uint8_t *)calloc(local.vertex_count, 1);
    double inv[3][3], invt[3];
    {
      double m00 = matrix[0][0], m01 = matrix[0][1], m02 = matrix[0][2];
      double m10 = matrix[1][0], m11 = matrix[1][1], m12 = matrix[1][2];
      double m20 = matrix[2][0], m21 = matrix[2][1], m22 = matrix[2][2];
      double det = m00 * (m11 * m22 - m12 * m21) -
                   m01 * (m10 * m22 - m12 * m20) +
                   m02 * (m10 * m21 - m11 * m20);
      if (!mask || fabs(det) < 1e-300) {
        free(mask);
      } else {
        double id = 1.0 / det;
        inv[0][0] = (m11 * m22 - m12 * m21) * id;
        inv[0][1] = (m02 * m21 - m01 * m22) * id;
        inv[0][2] = (m01 * m12 - m02 * m11) * id;
        inv[1][0] = (m12 * m20 - m10 * m22) * id;
        inv[1][1] = (m00 * m22 - m02 * m20) * id;
        inv[1][2] = (m02 * m10 - m00 * m12) * id;
        inv[2][0] = (m10 * m21 - m11 * m20) * id;
        inv[2][1] = (m01 * m20 - m00 * m21) * id;
        inv[2][2] = (m00 * m11 - m01 * m10) * id;
        for (int d = 0; d < 3; ++d)
          invt[d] = -(inv[d][0] * matrix[0][3] + inv[d][1] * matrix[1][3] +
                      inv[d][2] * matrix[2][3]);
        for (size_t t = 0; t < local.triangle_count; ++t) {
          tvdb_triangle tr = local.triangles[t];
          tvdb_vec3f p0 = local.vertices[tr.v0], p1 = local.vertices[tr.v1],
                     p2 = local.vertices[tr.v2];
          double e1[3] = {p2.x - p0.x, p2.y - p0.y, p2.z - p0.z};
          double e2[3] = {p1.x - p0.x, p1.y - p0.y, p1.z - p0.z};
          double nrm[3] = {e1[1] * e2[2] - e1[2] * e2[1],
                           e1[2] * e2[0] - e1[0] * e2[2],
                           e1[0] * e2[1] - e1[1] * e2[0]};
          double nl = sqrt(nrm[0] * nrm[0] + nrm[1] * nrm[1] + nrm[2] * nrm[2]);
          if (!(nl > 0)) continue;
          nrm[0] /= nl; nrm[1] /= nl; nrm[2] /= nl;
          double cen[3] = {(p0.x + p1.x + p2.x) / 3.0,
                           (p0.y + p1.y + p2.y) / 3.0,
                           (p0.z + p1.z + p2.z) / 3.0};
          double idx[3];
          for (int d = 0; d < 3; ++d)
            idx[d] = inv[d][0] * cen[0] + inv[d][1] * cen[1] +
                     inv[d][2] * cen[2] + invt[d];
          int32_t ccoord[3];
          int bad = 0;
          for (int d = 0; d < 3; ++d) {
            double r = floor(idx[d] + 0.5);
            if (r < (double)INT32_MIN || r > (double)INT32_MAX) bad = 1;
            ccoord[d] = (int32_t)r;
          }
          if (bad) continue;
          float grad[3];
          vtm_gradient(&acc, ccoord, grad);
          double dot = grad[0] * nrm[0] + grad[1] * nrm[1] + grad[2] * nrm[2];
          if (dot < -0.5) {
            mask[tr.v0] = 1;
            mask[tr.v1] = 1;
            mask[tr.v2] = 1;
          }
        }
        double *accpos = (double *)calloc(local.vertex_count * 3, sizeof(double));
        unsigned *updates = (unsigned *)calloc(local.vertex_count, sizeof(unsigned));
        if (accpos && updates) {
          for (size_t q = 0; q < local.quad_count; ++q) {
            tvdb_quad qd = local.quads[q];
            uint32_t vs[4] = {qd.v0, qd.v1, qd.v2, qd.v3};
            for (int v = 0; v < 4; ++v) {
              uint32_t pi = vs[v];
              if (pi >= local.vertex_count || !mask[pi]) continue;
              for (int u = 0; u < 4; ++u) {
                tvdb_vec3f p = local.vertices[vs[u]];
                accpos[pi * 3 + 0] += p.x;
                accpos[pi * 3 + 1] += p.y;
                accpos[pi * 3 + 2] += p.z;
              }
              updates[pi] += 4;
            }
          }
          for (size_t t = 0; t < local.triangle_count; ++t) {
            tvdb_triangle tr = local.triangles[t];
            uint32_t vs[3] = {tr.v0, tr.v1, tr.v2};
            for (int v = 0; v < 3; ++v) {
              uint32_t pi = vs[v];
              if (pi >= local.vertex_count || !mask[pi]) continue;
              for (int u = 0; u < 3; ++u) {
                tvdb_vec3f p = local.vertices[vs[u]];
                accpos[pi * 3 + 0] += p.x;
                accpos[pi * 3 + 1] += p.y;
                accpos[pi * 3 + 2] += p.z;
              }
              updates[pi] += 3;
            }
          }
          for (size_t i = 0; i < local.vertex_count; ++i) {
            if (!updates[i]) continue;
            double w = 1.0 / (double)updates[i];
            local.vertices[i].x = (float)(accpos[i * 3 + 0] * w);
            local.vertices[i].y = (float)(accpos[i * 3 + 1] * w);
            local.vertices[i].z = (float)(accpos[i * 3 + 2] * w);
          }
        }
        free(accpos);
        free(updates);
        free(mask);
      }
    }
  }

  /* OpenVDB volumeToMesh emits the dual surface with inward winding for a
   * negative-inside level set (VisACD flips it the same way); normalize to
   * tinyvdb's outward convention for all extraction modes. */
  for (size_t i = 0; i < local.quad_count; ++i) {
    tvdb_quad *q = &local.quads[i];
    uint32_t t = q->v1; q->v1 = q->v3; q->v3 = t;
  }
  for (size_t i = 0; i < local.triangle_count; ++i) {
    tvdb_triangle *t = &local.triangles[i];
    uint32_t w = t->v1; t->v1 = t->v2; t->v2 = w;
  }
  if (res) {
    res->vertices = local.vertex_count;
    res->quads = local.quad_count;
    res->triangles = local.triangle_count;
    res->merged_regions = nregions;
  }
  {
    tvdb_polygon_mesh_t old = *out;
    *out = local;
    tvdb_polygon_mesh_free(&old);
  }
  st = TVDB_OK;

done:
  if (st != TVDB_OK) tvdb_polygon_mesh_free(&local);
  free(cells);
  free(table);
  free(region_cell_head);
  free(region_cell_next);
  keyset_free(&protected);
  tvdb_tree_index_destroy(&index);
  return st;
}

/* ---------------- public orchestrator ---------------- */

static int vtm_mesh_inputs_valid(const tvdb_triangle_mesh *mesh) {
  if (!mesh || !mesh->vertices || !mesh->faces || mesh->vertex_count == 0 ||
      mesh->face_count == 0)
    return 0;
  for (size_t i = 0; i < mesh->vertex_count; ++i) {
    const tvdb_vec3f v = mesh->vertices[i];
    if (!isfinite(v.x) || !isfinite(v.y) || !isfinite(v.z)) return 0;
  }
  for (size_t i = 0; i < mesh->face_count; ++i) {
    const tvdb_triangle f = mesh->faces[i];
    if (f.v0 >= mesh->vertex_count || f.v1 >= mesh->vertex_count ||
        f.v2 >= mesh->vertex_count)
      return 0;
  }
  return 1;
}

tvdb_status_t tvdb_mesh_remesh_ex(const tvdb_triangle_mesh *mesh,
                                  const tvdb_remesh_options_t *options,
                                  tvdb_thread_pool_t *pool,
                                  tvdb_polygon_mesh_t *out,
                                  tvdb_remesh_result_t *result,
                                  tvdb_error_t *err) {
  tvdb_remesh_result_t zero = {0};
  if (result) *result = zero;
  if (!out)
    return remesh_error(err, TVDB_ERROR_INVALID_ARGUMENT, "remesh output is NULL");
  if (out->vertex_count > out->vertex_capacity || out->quad_count > out->quad_capacity ||
      out->triangle_count > out->triangle_capacity ||
      (out->vertex_capacity && !out->vertices) ||
      (out->quad_capacity && !out->quads) ||
      (out->triangle_capacity && !out->triangles))
    return remesh_error(err, TVDB_ERROR_INVALID_ARGUMENT, "invalid remesh output");
  if (!options)
    return remesh_error(err, TVDB_ERROR_INVALID_ARGUMENT, "remesh options are NULL");
  if (!vtm_mesh_inputs_valid(mesh))
    return remesh_error(err, TVDB_ERROR_INVALID_ARGUMENT, "invalid remesh mesh");
  if (!isfinite(options->voxel_size) || options->voxel_size <= 0 ||
      !isfinite(options->isovalue) || !isfinite(options->adaptivity) ||
      options->adaptivity < 0.0 || options->adaptivity > 1.0)
    return remesh_error(err, TVDB_ERROR_INVALID_ARGUMENT, "invalid remesh options");
  if (options->extraction != TVDB_REMESH_EXTRACT_DMC1 &&
      options->extraction != TVDB_REMESH_EXTRACT_OPENVDB_DUAL &&
      options->extraction != TVDB_REMESH_EXTRACT_CLASSIC_MC)
    return remesh_error(err, TVDB_ERROR_INVALID_ARGUMENT, "invalid remesh extraction mode");
  if (options->sign != TVDB_LEVEL_SET_SIGN_WINDING_FAST &&
      options->sign != TVDB_LEVEL_SET_SIGN_WINDING_EXACT)
    return remesh_error(err, TVDB_ERROR_INVALID_ARGUMENT, "invalid remesh sign mode");
  unsigned known = TVDB_REMESH_FLAG_UNSIGNED | TVDB_REMESH_FLAG_DISABLE_RENORMALIZATION |
                   TVDB_REMESH_FLAG_DISABLE_BAND_TRIMMING;
  if (options->flags & ~known)
    return remesh_error(err, TVDB_ERROR_INVALID_ARGUMENT, "unknown remesh flags");
  const int unsigned_distance = (options->flags & TVDB_REMESH_FLAG_UNSIGNED) != 0;
  float h = options->voxel_size;
  float ext = options->exterior_width > 0 ? options->exterior_width : 3.0f * h;
  float intr = options->interior_width > 0 ? options->interior_width : 3.0f * h;
  if (!isfinite(ext) || ext <= 0 || !isfinite(intr) || intr <= 0)
    return remesh_error(err, TVDB_ERROR_INVALID_ARGUMENT, "invalid remesh band width");
  float iso = options->isovalue;
  if (unsigned_distance) {
    if (!(iso > 0) || !(iso < ext))
      return remesh_error(err, TVDB_ERROR_INVALID_ARGUMENT,
                          "unsigned remesh requires 0 < isovalue < exterior_width");
  } else if (!(iso < ext) || !(iso > -intr)) {
    return remesh_error(err, TVDB_ERROR_INVALID_ARGUMENT,
                        "remesh isovalue is outside the narrow band");
  }

  tvdb_mesh_level_set_options_t ls_opt;
  memset(&ls_opt, 0, sizeof(ls_opt));
  ls_opt.voxel_size = h;
  ls_opt.exterior_width = ext;
  ls_opt.interior_width = intr;
  ls_opt.sign = options->sign;
  ls_opt.unsigned_distance = unsigned_distance != 0;
  ls_opt.max_voxels = options->max_voxels;
  ls_opt.grid_name = "surface";
  tvdb_grid_t field = {0};
  tvdb_mesh_level_set_result_t ls_res = {0};
  tvdb_status_t st = tvdb_mesh_to_level_set(mesh, &ls_opt, pool, &field, &ls_res, err);
  if (st != TVDB_OK) return st;

  tvdb_polygon_mesh_t local;
  tvdb_polygon_mesh_init(&local);
  size_t merged_regions = 0;
  if (options->extraction == TVDB_REMESH_EXTRACT_DMC1) {
    tvdb_quad_mesh qm;
    tvdb_quad_mesh_init(&qm);
    st = tvdb_grid_volume_to_mesh_dual_one_ex(&field, iso, options->max_cells, pool,
                                              &qm, NULL, err);
    if (st == TVDB_OK) {
      local.vertices = qm.vertices;
      local.vertex_count = qm.vertex_count;
      local.vertex_capacity = qm.vertex_capacity;
      local.quads = qm.quads;
      local.quad_count = qm.quad_count;
      local.quad_capacity = qm.quad_capacity;
      memset(&qm, 0, sizeof(qm));
    }
    tvdb_quad_mesh_free(&qm);
  } else if (options->extraction == TVDB_REMESH_EXTRACT_CLASSIC_MC) {
    tvdb_triangle_mesh tm;
    tvdb_triangle_mesh_init(&tm);
    st = tvdb_grid_volume_to_mesh(&field, iso, 0.0, options->max_cells, &tm, err);
    if (st == TVDB_OK) {
      local.vertices = tm.vertices;
      local.vertex_count = tm.vertex_count;
      local.vertex_capacity = tm.vertex_capacity;
      local.triangles = tm.faces;
      local.triangle_count = tm.face_count;
      local.triangle_capacity = tm.face_capacity;
      memset(&tm, 0, sizeof(tm));
      st = TVDB_OK;
    }
    tvdb_triangle_mesh_init(&tm);
  } else {
    tvdb_remesh_result_t r = {0};
    st = vtm_extract_openvdb_dual(&field, iso, options, &local, &r, err);
    merged_regions = r.merged_regions;
  }
  tvdb_grid_destroy_owned(&field);
  if (st != TVDB_OK) {
    tvdb_polygon_mesh_free(&local);
    return st;
  }
  /* Commit: replace output only after full success. */
  {
    tvdb_polygon_mesh_t old = *out;
    *out = local;
    tvdb_polygon_mesh_free(&old);
  }
  if (result) {
    result->level_set_voxels = ls_res.active_voxels;
    result->max_distance = ls_res.max_distance;
    result->vertices = out->vertex_count;
    result->quads = out->quad_count;
    result->triangles = out->triangle_count;
    result->merged_regions = merged_regions;
  }
  return TVDB_OK;
}

bool tvdb_mesh_remesh(const tvdb_triangle_mesh *mesh,
                      const tvdb_remesh_options_t *options,
                      tvdb_polygon_mesh_t *out) {
  return tvdb_mesh_remesh_ex(mesh, options, NULL, out, NULL, NULL) == TVDB_OK;
}

tvdb_status_t tvdb_polygon_mesh_to_triangles(const tvdb_polygon_mesh_t *poly,
                                             tvdb_triangle_mesh *out,
                                             tvdb_error_t *err) {
  if (!poly || !out)
    return remesh_error(err, TVDB_ERROR_INVALID_ARGUMENT, "invalid triangulate arguments");
  if ((poly->vertex_count && !poly->vertices) ||
      (poly->quad_count && !poly->quads) ||
      (poly->triangle_count && !poly->triangles))
    return remesh_error(err, TVDB_ERROR_INVALID_ARGUMENT, "invalid polygon mesh");
  size_t ntri = poly->quad_count * 2 + poly->triangle_count;
  if (poly->quad_count > SIZE_MAX / 2 ||
      ntri > (SIZE_MAX / sizeof(tvdb_triangle)))
    return remesh_error(err, TVDB_ERROR_INVALID_ARGUMENT, "triangulation overflow");
  tvdb_vec3f *verts = NULL;
  tvdb_triangle *faces = NULL;
  if (poly->vertex_count) {
    verts = (tvdb_vec3f *)malloc(poly->vertex_count * sizeof(*verts));
    if (!verts) return remesh_error(err, TVDB_ERROR_OUT_OF_MEMORY, "OOM");
    memcpy(verts, poly->vertices, poly->vertex_count * sizeof(*verts));
  }
  if (ntri) {
    faces = (tvdb_triangle *)malloc(ntri * sizeof(*faces));
    if (!faces) {
      free(verts);
      return remesh_error(err, TVDB_ERROR_OUT_OF_MEMORY, "OOM");
    }
  }
  size_t fi = 0;
  for (size_t i = 0; i < poly->quad_count; ++i) {
    tvdb_quad q = poly->quads[i];
    faces[fi++] = (tvdb_triangle){q.v0, q.v1, q.v2};
    faces[fi++] = (tvdb_triangle){q.v0, q.v2, q.v3};
  }
  for (size_t i = 0; i < poly->triangle_count; ++i) faces[fi++] = poly->triangles[i];
  /* Replace initialized owning output. */
  tvdb_triangle_mesh old = *out;
  free(old.vertices);
  free(old.faces);
  out->vertices = verts;
  out->vertex_count = out->vertex_capacity = poly->vertex_count;
  out->faces = faces;
  out->face_count = out->face_capacity = ntri;
  return TVDB_OK;
}

tvdb_status_t tvdb_mesh_remesh_triangles_ex(const tvdb_triangle_mesh *mesh,
                                            const tvdb_remesh_options_t *options,
                                            tvdb_thread_pool_t *pool,
                                            tvdb_triangle_mesh *out,
                                            tvdb_remesh_result_t *result,
                                            tvdb_error_t *err) {
  if (!out)
    return remesh_error(err, TVDB_ERROR_INVALID_ARGUMENT, "remesh output is NULL");
  tvdb_polygon_mesh_t poly;
  tvdb_polygon_mesh_init(&poly);
  tvdb_status_t st = tvdb_mesh_remesh_ex(mesh, options, pool, &poly, result, err);
  if (st == TVDB_OK) st = tvdb_polygon_mesh_to_triangles(&poly, out, err);
  tvdb_polygon_mesh_free(&poly);
  return st;
}
