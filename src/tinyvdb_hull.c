/* Copyright (c) 2026 Syoyo Fujita and TinyVDB authors
   SPDX-License-Identifier: Apache-2.0
 *
 * Simplified hull mesh: sparse level set -> watertight sparse DMC-1 at an
 * offset isovalue -> intersection-free quadric edge collapse -> tidy (flips
 * and distance-preserving tangential smoothing). See tinyvdb_hull.h.
 */
#include "tinyvdb_hull.h"

#include <float.h>
#include <math.h>
#include <stdlib.h>
#include <string.h>

#include "tinyvdb_mesh_conversion.h"
#include "tinyvdb_tree_internal.h"
#include "tinyvdb_winding.h"

/* ------------------------------------------------------------------------ */
/* Small vector helpers                                                      */
/* ------------------------------------------------------------------------ */

typedef struct {
  double x, y, z;
} hv3;

static hv3 v3(double x, double y, double z) {
  hv3 r = {x, y, z};
  return r;
}
static hv3 vadd(hv3 a, hv3 b) { return v3(a.x + b.x, a.y + b.y, a.z + b.z); }
static hv3 vsub(hv3 a, hv3 b) { return v3(a.x - b.x, a.y - b.y, a.z - b.z); }
static hv3 vscale(hv3 a, double s) { return v3(a.x * s, a.y * s, a.z * s); }
static double vdot(hv3 a, hv3 b) { return a.x * b.x + a.y * b.y + a.z * b.z; }
static hv3 vcross(hv3 a, hv3 b) {
  return v3(a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x);
}
static hv3 vmid(hv3 a, hv3 b) { return v3(0.5 * (a.x + b.x), 0.5 * (a.y + b.y), 0.5 * (a.z + b.z)); }

/* 4 sqrt(3) area / sum of squared edges: 1 for equilateral, 0 degenerate. */
static double tri_quality(hv3 a, hv3 b, hv3 c) {
  hv3 n = vcross(vsub(b, a), vsub(c, a));
  double area2 = sqrt(vdot(n, n));
  double s = vdot(vsub(b, a), vsub(b, a)) + vdot(vsub(c, b), vsub(c, b)) + vdot(vsub(a, c), vsub(a, c));
  return s > 0 ? 2.0 * sqrt(3.0) * area2 / s : 0.0;
}

/* ------------------------------------------------------------------------ */
/* Triangle-triangle intersection (Moller, with shared-vertex handling)      */
/* ------------------------------------------------------------------------ */

static double orient(hv3 a, hv3 b, hv3 c, hv3 d) {
  return vdot(vsub(b, a), vcross(vsub(c, a), vsub(d, a)));
}

/* Segment pq against triangle abc, closed (touching counts). */
static bool seg_tri(hv3 p, hv3 q, hv3 a, hv3 b, hv3 c) {
  double sp = orient(a, b, c, p), sq = orient(a, b, c, q);
  if ((sp > 0 && sq > 0) || (sp < 0 && sq < 0)) return false;
  if (sp == 0 && sq == 0) return false; /* coplanar: handled by the caller's area tests */
  double s1 = orient(p, q, a, b), s2 = orient(p, q, b, c), s3 = orient(p, q, c, a);
  return (s1 >= 0 && s2 >= 0 && s3 >= 0) || (s1 <= 0 && s2 <= 0 && s3 <= 0);
}

/* Coplanar overlap via 2D projection on the dominant axis. */
static int dominant_axis(hv3 n) {
  double ax = fabs(n.x), ay = fabs(n.y), az = fabs(n.z);
  return ax >= ay && ax >= az ? 0 : (ay >= az ? 1 : 2);
}
static void proj(hv3 p, int axis, double *u, double *v) {
  if (axis == 0) { *u = p.y; *v = p.z; }
  else if (axis == 1) { *u = p.z; *v = p.x; }
  else { *u = p.x; *v = p.y; }
}
static double cross2(double ax, double ay, double bx, double by, double cx, double cy) {
  return (bx - ax) * (cy - ay) - (by - ay) * (cx - ax);
}
static bool seg2_cross(const double *a, const double *b, const double *c, const double *d) {
  double d1 = cross2(c[0], c[1], d[0], d[1], a[0], a[1]);
  double d2 = cross2(c[0], c[1], d[0], d[1], b[0], b[1]);
  double d3 = cross2(a[0], a[1], b[0], b[1], c[0], c[1]);
  double d4 = cross2(a[0], a[1], b[0], b[1], d[0], d[1]);
  return ((d1 > 0) != (d2 > 0)) && ((d3 > 0) != (d4 > 0)) && d1 != 0 && d2 != 0 && d3 != 0 && d4 != 0;
}
static bool point_in_tri2(const double *p, const double *a, const double *b, const double *c) {
  double s1 = cross2(a[0], a[1], b[0], b[1], p[0], p[1]);
  double s2 = cross2(b[0], b[1], c[0], c[1], p[0], p[1]);
  double s3 = cross2(c[0], c[1], a[0], a[1], p[0], p[1]);
  return (s1 > 0 && s2 > 0 && s3 > 0) || (s1 < 0 && s2 < 0 && s3 < 0);
}
static bool coplanar_overlap(const hv3 *t, const hv3 *u, int shared) {
  hv3 n = vcross(vsub(t[1], t[0]), vsub(t[2], t[0]));
  int axis = dominant_axis(n);
  double a[3][2], b[3][2];
  for (int i = 0; i < 3; ++i) {
    proj(t[i], axis, &a[i][0], &a[i][1]);
    proj(u[i], axis, &b[i][0], &b[i][1]);
  }
  for (int i = 0; i < 3; ++i)
    for (int j = 0; j < 3; ++j)
      if (seg2_cross(a[i], a[(i + 1) % 3], b[j], b[(j + 1) % 3])) return true;
  /* Containment (only meaningful when no vertex is shared). */
  if (!shared) {
    if (point_in_tri2(a[0], b[0], b[1], b[2]) || point_in_tri2(b[0], a[0], a[1], a[2])) return true;
  }
  return false;
}

/* t and u share `shared` vertices (0 or 1). With one shared vertex the
 * triangles are placed so t[0] == u[0]. */
static bool tri_tri(const hv3 *t, const hv3 *u, int shared) {
  double du[3], dt[3];
  for (int i = 0; i < 3; ++i) du[i] = orient(t[0], t[1], t[2], u[i]);
  for (int i = 0; i < 3; ++i) dt[i] = orient(u[0], u[1], u[2], t[i]);
  if (du[0] == 0 && du[1] == 0 && du[2] == 0) return coplanar_overlap(t, u, shared);
  if (shared == 1) {
    /* Opposite edge of each triangle against the other triangle, and the
     * two edges incident to the shared vertex against the other. */
    if (seg_tri(t[1], t[2], u[0], u[1], u[2])) return true;
    if (seg_tri(u[1], u[2], t[0], t[1], t[2])) return true;
    /* Edges leaving the shared vertex touch the other triangle there, so
     * they are not tested; a crossing through the interior also crosses an
     * opposite edge unless it ends inside, which the next mesh edit or the
     * final whole-mesh count catches. */
    return false;
  }
  if ((du[0] > 0 && du[1] > 0 && du[2] > 0) || (du[0] < 0 && du[1] < 0 && du[2] < 0)) return false;
  if ((dt[0] > 0 && dt[1] > 0 && dt[2] > 0) || (dt[0] < 0 && dt[1] < 0 && dt[2] < 0)) return false;
  for (int i = 0; i < 3; ++i) {
    if (seg_tri(t[i], t[(i + 1) % 3], u[0], u[1], u[2])) return true;
    if (seg_tri(u[i], u[(i + 1) % 3], t[0], t[1], t[2])) return true;
  }
  return false;
}

/* ------------------------------------------------------------------------ */
/* Working mesh                                                              */
/* ------------------------------------------------------------------------ */

typedef struct {
  uint32_t *items;
  uint32_t count, cap;
} ulist;

static bool ulist_push(ulist *l, uint32_t v) {
  if (l->count == l->cap) {
    uint32_t cap = l->cap ? 2 * l->cap : 8;
    uint32_t *items = (uint32_t *)realloc(l->items, cap * sizeof(uint32_t));
    if (!items) return false;
    l->items = items;
    l->cap = cap;
  }
  l->items[l->count++] = v;
  return true;
}
static void ulist_remove(ulist *l, uint32_t v) {
  for (uint32_t i = 0; i < l->count; ++i)
    if (l->items[i] == v) {
      l->items[i] = l->items[--l->count];
      return;
    }
}

typedef struct {
  uint64_t key;
  ulist faces;
} gcell;

typedef struct {
  hv3 *p;
  uint32_t (*f)[3];
  unsigned char *alive;
  uint32_t *fstamp;     /* face visit stamp for grid queries */
  uint32_t stamp;
  ulist *vf;            /* vertex -> incident faces */
  uint32_t *vversion;
  double (*q)[10];
  size_t nv, nf, live_faces;
  /* hash grid */
  gcell *cells;
  size_t cell_cap, cell_count;
  double cell, origin[3];
  /* source queries */
  const tvdb_mesh_sdf_t *sdf;
  const tvdb_winding_t *winding;
  double offset, max_error, min_clearance, min_quality, voxel;
  bool enclose;
  bool unsigned_mode;   /* no winding sign: inside/outside is not defined */
  void *source_grid;    /* hmesh over the input triangles (enclose only) */
  tvdb_hull_result_t *res;
} hmesh;

static uint64_t cell_key(int64_t x, int64_t y, int64_t z) {
  return ((uint64_t)(x & 0x1fffff) << 42) | ((uint64_t)(y & 0x1fffff) << 21) | (uint64_t)(z & 0x1fffff);
}
static uint64_t hash64(uint64_t k) {
  k ^= k >> 33; k *= 0xff51afd7ed558ccdULL; k ^= k >> 33; k *= 0xc4ceb9fe1a85ec53ULL; k ^= k >> 33;
  return k;
}
static gcell *grid_find(hmesh *m, uint64_t key, bool create) {
  if (create && 2 * (m->cell_count + 1) > m->cell_cap) {
    size_t cap = m->cell_cap ? 2 * m->cell_cap : 4096;
    gcell *cells = (gcell *)calloc(cap, sizeof(gcell));
    if (!cells) return NULL;
    for (size_t i = 0; i < m->cell_cap; ++i) {
      if (!m->cells[i].faces.cap) continue;
      size_t h = hash64(m->cells[i].key) & (cap - 1);
      while (cells[h].faces.cap) h = (h + 1) & (cap - 1);
      cells[h] = m->cells[i];
    }
    free(m->cells);
    m->cells = cells;
    m->cell_cap = cap;
  }
  if (!m->cell_cap) return NULL;
  size_t h = hash64(key) & (m->cell_cap - 1);
  while (m->cells[h].faces.cap) {
    if (m->cells[h].key == key) return &m->cells[h];
    h = (h + 1) & (m->cell_cap - 1);
  }
  if (!create) return NULL;
  m->cells[h].key = key;
  m->cells[h].faces.items = (uint32_t *)malloc(8 * sizeof(uint32_t));
  if (!m->cells[h].faces.items) return NULL;
  m->cells[h].faces.cap = 8;
  m->cells[h].faces.count = 0;
  ++m->cell_count;
  return &m->cells[h];
}

static void face_box(const hmesh *m, const hv3 *t, int64_t lo[3], int64_t hi[3]) {
  double mn[3] = {t[0].x, t[0].y, t[0].z}, mx[3] = {t[0].x, t[0].y, t[0].z};
  for (int i = 1; i < 3; ++i) {
    double c[3] = {t[i].x, t[i].y, t[i].z};
    for (int k = 0; k < 3; ++k) {
      mn[k] = fmin(mn[k], c[k]);
      mx[k] = fmax(mx[k], c[k]);
    }
  }
  for (int k = 0; k < 3; ++k) {
    lo[k] = (int64_t)floor((mn[k] - m->origin[k]) / m->cell);
    hi[k] = (int64_t)floor((mx[k] - m->origin[k]) / m->cell);
  }
}

static void tri_points(const hmesh *m, uint32_t f, hv3 *t) {
  for (int i = 0; i < 3; ++i) t[i] = m->p[m->f[f][i]];
}

static bool grid_insert(hmesh *m, uint32_t f) {
  hv3 t[3];
  tri_points(m, f, t);
  int64_t lo[3], hi[3];
  face_box(m, t, lo, hi);
  for (int64_t x = lo[0]; x <= hi[0]; ++x)
    for (int64_t y = lo[1]; y <= hi[1]; ++y)
      for (int64_t z = lo[2]; z <= hi[2]; ++z) {
        gcell *c = grid_find(m, cell_key(x, y, z), true);
        if (!c) return false;
        if (c->faces.count >= 32) { /* drop dead entries */
          uint32_t k = 0;
          for (uint32_t i = 0; i < c->faces.count; ++i)
            if (m->alive[c->faces.items[i]]) c->faces.items[k++] = c->faces.items[i];
          c->faces.count = k;
        }
        if (!ulist_push(&c->faces, f)) return false;
      }
  return true;
}

/* Does triangle t (vertex ids ids, -1 for a new position) hit any live face
 * other than those in `skip` (sorted small list)? */
static bool contains_id(const uint32_t *ids, int n, uint32_t v) {
  for (int i = 0; i < n; ++i)
    if (ids[i] == v) return true;
  return false;
}

static bool hits_any(hmesh *m, const hv3 *t, const uint32_t ids[3], const uint32_t *skip, size_t nskip) {
  int64_t lo[3], hi[3];
  face_box(m, t, lo, hi);
  if (++m->stamp == 0) {
    memset(m->fstamp, 0, m->nf * sizeof(uint32_t));
    m->stamp = 1;
  }
  for (size_t i = 0; i < nskip; ++i) m->fstamp[skip[i]] = m->stamp;
  for (int64_t x = lo[0]; x <= hi[0]; ++x)
    for (int64_t y = lo[1]; y <= hi[1]; ++y)
      for (int64_t z = lo[2]; z <= hi[2]; ++z) {
        gcell *c = grid_find(m, cell_key(x, y, z), false);
        if (!c) continue;
        for (uint32_t i = 0; i < c->faces.count; ++i) {
          uint32_t g = c->faces.items[i];
          if (!m->alive[g] || m->fstamp[g] == m->stamp) continue;
          m->fstamp[g] = m->stamp;
          uint32_t gi[3] = {m->f[g][0], m->f[g][1], m->f[g][2]};
          int shared = 0, ti = -1, ui = -1;
          for (int a = 0; a < 3; ++a)
            for (int b = 0; b < 3; ++b)
              if (ids[a] == gi[b]) { ++shared; ti = a; ui = b; }
          if (shared >= 2) continue; /* edge neighbours: covered by flip checks */
          hv3 u[3], tt[3];
          if (shared == 1) {
            for (int k = 0; k < 3; ++k) {
              tt[k] = t[(ti + k) % 3];
              u[k] = m->p[gi[(ui + k) % 3]];
            }
          } else {
            for (int k = 0; k < 3; ++k) {
              tt[k] = t[k];
              u[k] = m->p[gi[k]];
            }
          }
          if (tri_tri(tt, u, shared)) return true;
        }
      }
  return false;
}

/* Does triangle t touch or cross any input triangle? `src` holds the input
 * in its own hash grid. Touching counts, so a face that passes lies strictly
 * off the input surface. */
static bool hits_source(void *grid, const hv3 *t) {
  hmesh *src = (hmesh *)grid;
  int64_t lo[3], hi[3];
  face_box(src, t, lo, hi);
  if (++src->stamp == 0) {
    memset(src->fstamp, 0, src->nf * sizeof(uint32_t));
    src->stamp = 1;
  }
  for (int64_t x = lo[0]; x <= hi[0]; ++x)
    for (int64_t y = lo[1]; y <= hi[1]; ++y)
      for (int64_t z = lo[2]; z <= hi[2]; ++z) {
        gcell *c = grid_find(src, cell_key(x, y, z), false);
        if (!c) continue;
        for (uint32_t i = 0; i < c->faces.count; ++i) {
          uint32_t g = c->faces.items[i];
          if (src->fstamp[g] == src->stamp) continue;
          src->fstamp[g] = src->stamp;
          hv3 u[3];
          tri_points(src, g, u);
          hv3 n = vcross(vsub(u[1], u[0]), vsub(u[2], u[0]));
          if (!(vdot(n, n) > 0)) continue; /* degenerate input faces are ignored */
          if (tri_tri(t, u, 0)) return true;
        }
      }
  return false;
}

/* ------------------------------------------------------------------------ */
/* Source distance                                                           */
/* ------------------------------------------------------------------------ */

/* Signed distance to the input: negative inside (winding >= 0.5). */
static double source_distance(const hmesh *m, hv3 p) {
  double q[3] = {p.x, p.y, p.z}, d = 0;
  if (tvdb_mesh_sdf_distance(m->sdf, q, &d, NULL) != TVDB_OK) return NAN;
  if (m->unsigned_mode) return d;
  double w = tvdb_winding_eval(m->winding, q);
  return w >= 0.5 ? -d : d;
}

static double unsigned_distance(const hmesh *m, hv3 p) {
  double q[3] = {p.x, p.y, p.z}, d = 0;
  if (tvdb_mesh_sdf_distance(m->sdf, q, &d, NULL) != TVDB_OK) return NAN;
  return d;
}

/* Distance band of a changed face. Enclosure is exact: the face must not
 * touch the input (hits_source), and the caller checks with the winding
 * number that the one vertex that moved is outside; the other corners were
 * already outside, so the whole face is. The upper band (at most
 * offset + max_error from the input) is sampled on a barycentric lattice
 * with spacing about four voxels (at most 4 subdivisions). */
static bool tri_distance_ok(hmesh *m, const hv3 *t) {
  if (m->enclose && m->source_grid && hits_source(m->source_grid, t)) return false;
  double len = 0;
  for (int i = 0; i < 3; ++i) len = fmax(len, sqrt(vdot(vsub(t[i], t[(i + 1) % 3]), vsub(t[i], t[(i + 1) % 3]))));
  int n = (int)ceil(len / (4.0 * m->voxel));
  if (n < 1) n = 1;
  if (n > 4) n = 4;
  for (int i = 0; i <= n; ++i)
    for (int j = 0; i + j <= n; ++j) {
      double a = (double)i / n, b = (double)j / n, c = 1.0 - a - b;
      hv3 p = vadd(vadd(vscale(t[0], c), vscale(t[1], a)), vscale(t[2], b));
      double d = unsigned_distance(m, p);
      if (!(d == d) || d > m->offset + m->max_error) return false;
    }
  return true;
}

/* A moved vertex must stay outside the input, at least min_clearance away. */
static bool point_ok(const hmesh *m, hv3 p) {
  if (!m->enclose) return true;
  double d = source_distance(m, p);
  return d == d && d >= m->min_clearance;
}

/* ------------------------------------------------------------------------ */
/* Quadrics                                                                  */
/* ------------------------------------------------------------------------ */

static void quadric_add_plane(double *q, hv3 n, double d, double w) {
  double a = n.x, b = n.y, c = n.z;
  q[0] += w * a * a; q[1] += w * a * b; q[2] += w * a * c; q[3] += w * a * d;
  q[4] += w * b * b; q[5] += w * b * c; q[6] += w * b * d;
  q[7] += w * c * c; q[8] += w * c * d; q[9] += w * d * d;
}
static double quadric_eval(const double *q, hv3 p) {
  double x = p.x, y = p.y, z = p.z;
  return q[0] * x * x + 2 * q[1] * x * y + 2 * q[2] * x * z + 2 * q[3] * x + q[4] * y * y +
         2 * q[5] * y * z + 2 * q[6] * y + q[7] * z * z + 2 * q[8] * z + q[9];
}
/* Minimizer with a weak pull toward `mid` (a flat region's quadric is rank 1). */
static hv3 quadric_min(const double *q0, hv3 mid) {
  double q[10];
  memcpy(q, q0, sizeof(q));
  double w = 1e-3 * (q[0] + q[4] + q[7]);
  if (!(w > 0)) return mid;
  q[0] += w; q[4] += w; q[7] += w;
  q[3] -= w * mid.x; q[6] -= w * mid.y; q[8] -= w * mid.z;
  double A[3][3] = {{q[0], q[1], q[2]}, {q[1], q[4], q[5]}, {q[2], q[5], q[7]}};
  double bv[3] = {-q[3], -q[6], -q[8]};
  double det = A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1]) -
               A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0]) +
               A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]);
  if (!(fabs(det) > 1e-300)) return mid;
  double x[3];
  for (int k = 0; k < 3; ++k) {
    double M[3][3];
    memcpy(M, A, sizeof(M));
    for (int r = 0; r < 3; ++r) M[r][k] = bv[r];
    x[k] = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) -
            M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0]) +
            M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0])) / det;
  }
  hv3 r = v3(x[0], x[1], x[2]);
  return isfinite(r.x) && isfinite(r.y) && isfinite(r.z) ? r : mid;
}

/* ------------------------------------------------------------------------ */
/* Edge collapse                                                             */
/* ------------------------------------------------------------------------ */

typedef struct {
  double cost;
  uint32_t a, b, va, vb;
} cand;

typedef struct {
  cand *items;
  size_t count, cap;
} heap;

static bool cand_less(const cand *x, const cand *y) {
  if (x->cost != y->cost) return x->cost < y->cost;
  if (x->a != y->a) return x->a < y->a;
  return x->b < y->b;
}
static bool heap_push(heap *h, cand c) {
  if (h->count == h->cap) {
    size_t cap = h->cap ? 2 * h->cap : 1024;
    cand *items = (cand *)realloc(h->items, cap * sizeof(cand));
    if (!items) return false;
    h->items = items;
    h->cap = cap;
  }
  size_t i = h->count++;
  h->items[i] = c;
  while (i && cand_less(&h->items[i], &h->items[(i - 1) / 2])) {
    cand t = h->items[i];
    h->items[i] = h->items[(i - 1) / 2];
    h->items[(i - 1) / 2] = t;
    i = (i - 1) / 2;
  }
  return true;
}
static cand heap_pop(heap *h) {
  cand top = h->items[0];
  h->items[0] = h->items[--h->count];
  size_t i = 0;
  for (;;) {
    size_t l = 2 * i + 1, r = l + 1, s = i;
    if (l < h->count && cand_less(&h->items[l], &h->items[s])) s = l;
    if (r < h->count && cand_less(&h->items[r], &h->items[s])) s = r;
    if (s == i) break;
    cand t = h->items[i];
    h->items[i] = h->items[s];
    h->items[s] = t;
    i = s;
  }
  return top;
}

static double edge_cost(const hmesh *m, uint32_t a, uint32_t b) {
  double q[10];
  for (int k = 0; k < 10; ++k) q[k] = m->q[a][k] + m->q[b][k];
  hv3 mid = vmid(m->p[a], m->p[b]);
  hv3 p = quadric_min(q, mid);
  hv3 d = vsub(m->p[a], m->p[b]);
  /* A small length term coarsens flat regions evenly. */
  return fmax(0.0, quadric_eval(q, p)) + 1e-3 * vdot(d, d) * (q[0] + q[4] + q[7]);
}

static bool push_vertex_edges(hmesh *m, heap *h, uint32_t a) {
  ulist *l = &m->vf[a];
  for (uint32_t i = 0; i < l->count; ++i) {
    uint32_t f = l->items[i];
    for (int k = 0; k < 3; ++k) {
      uint32_t b = m->f[f][k];
      if (b == a) continue;
      /* each undirected edge once per face pair; duplicates are harmless */
      uint32_t x = a < b ? a : b, y = a < b ? b : a;
      cand c = {edge_cost(m, x, y), x, y, m->vversion[x], m->vversion[y]};
      if (!heap_push(h, c)) return false;
    }
  }
  return true;
}

static void face_other(const hmesh *m, uint32_t f, uint32_t v, uint32_t *x, uint32_t *y) {
  for (int k = 0; k < 3; ++k)
    if (m->f[f][k] == v) {
      *x = m->f[f][(k + 1) % 3];
      *y = m->f[f][(k + 2) % 3];
      return;
    }
}

/* Collapse edge (a,b) into a at position p, if every check passes. */
static int try_collapse(hmesh *m, uint32_t a, uint32_t b, hv3 p) {
  /* Faces on the edge. */
  uint32_t edge_faces[2];
  int ne = 0;
  for (uint32_t i = 0; i < m->vf[a].count; ++i) {
    uint32_t f = m->vf[a].items[i];
    if (m->f[f][0] == b || m->f[f][1] == b || m->f[f][2] == b) {
      if (ne == 2) return 0;
      edge_faces[ne++] = f;
    }
  }
  if (ne != 2) return 0;
  /* Link condition: common neighbours are exactly the two opposite vertices. */
  uint32_t opp[2];
  for (int e = 0; e < 2; ++e)
    for (int k = 0; k < 3; ++k)
      if (m->f[edge_faces[e]][k] != a && m->f[edge_faces[e]][k] != b) opp[e] = m->f[edge_faces[e]][k];
  if (opp[0] == opp[1]) return 0;
  size_t common = 0;
  for (uint32_t i = 0; i < m->vf[a].count; ++i) {
    uint32_t f = m->vf[a].items[i];
    for (int k = 0; k < 3; ++k) {
      uint32_t v = m->f[f][k];
      if (v == a || v == b) continue;
      bool in_b = false;
      for (uint32_t j = 0; j < m->vf[b].count && !in_b; ++j) {
        uint32_t g = m->vf[b].items[j];
        in_b = m->f[g][0] == v || m->f[g][1] == v || m->f[g][2] == v;
      }
      if (in_b && v != opp[0] && v != opp[1]) return 0;
      if (in_b) ++common;
    }
  }
  (void)common;
  /* Skip list: the star of a and b. */
  uint32_t skip_buf[256];
  size_t nskip = 0;
  for (int s = 0; s < 2; ++s) {
    ulist *l = &m->vf[s ? b : a];
    for (uint32_t i = 0; i < l->count; ++i) {
      if (nskip == 256) return 0;
      skip_buf[nskip++] = l->items[i];
    }
  }
  /* Check every surviving face of the star at its new position: no flip,
   * star quality (worst triangle) not below min(floor, old worst), then
   * the distance band and intersections (the expensive checks) last. */
  if (!point_ok(m, p)) { ++m->res->rejected_distance; return 0; }
  double old_min = 1.0, new_min = 1.0;
  for (int pass = 0; pass < 2; ++pass) {
    if (pass == 1 && new_min < fmin(m->min_quality, old_min)) {
      ++m->res->rejected_quality;
      return 0;
    }
    for (int s = 0; s < 2; ++s) {
      uint32_t v = s ? b : a;
      ulist *l = &m->vf[v];
      for (uint32_t i = 0; i < l->count; ++i) {
        uint32_t f = l->items[i];
        if (s == 1 && (m->f[f][0] == a || m->f[f][1] == a || m->f[f][2] == a)) continue; /* seen */
        hv3 told[3], tnew[3];
        uint32_t ids[3];
        for (int k = 0; k < 3; ++k) {
          uint32_t w = m->f[f][k];
          told[k] = m->p[w];
          bool moved = w == a || w == b;
          tnew[k] = moved ? p : m->p[w];
          ids[k] = moved ? a : w;
        }
        if (pass == 0) old_min = fmin(old_min, tri_quality(told[0], told[1], told[2]));
        if (f == edge_faces[0] || f == edge_faces[1]) continue;
        if (pass == 0) {
          hv3 n0 = vcross(vsub(told[1], told[0]), vsub(told[2], told[0]));
          hv3 n1 = vcross(vsub(tnew[1], tnew[0]), vsub(tnew[2], tnew[0]));
          double l0 = sqrt(vdot(n0, n0)), l1 = sqrt(vdot(n1, n1));
          if (!(l1 > 0) || vdot(n0, n1) < 0.5 * l0 * l1) return 0; /* flip or >60 deg turn */
          new_min = fmin(new_min, tri_quality(tnew[0], tnew[1], tnew[2]));
          continue;
        }
        if (!tri_distance_ok(m, tnew)) { ++m->res->rejected_distance; return 0; }
        if (hits_any(m, tnew, ids, skip_buf, nskip)) { ++m->res->rejected_intersection; return 0; }
      }
    }
  }
  /* Apply. */
  for (int e = 0; e < 2; ++e) {
    uint32_t f = edge_faces[e];
    m->alive[f] = 0;
    --m->live_faces;
    for (int k = 0; k < 3; ++k) ulist_remove(&m->vf[m->f[f][k]], f);
  }
  for (uint32_t i = 0; i < m->vf[b].count; ++i) {
    uint32_t f = m->vf[b].items[i];
    for (int k = 0; k < 3; ++k)
      if (m->f[f][k] == b) m->f[f][k] = a;
    if (!ulist_push(&m->vf[a], f)) return -1;
  }
  m->vf[b].count = 0;
  m->p[a] = p;
  for (int k = 0; k < 10; ++k) m->q[a][k] += m->q[b][k];
  ++m->vversion[a];
  ++m->vversion[b];
  for (uint32_t i = 0; i < m->vf[a].count; ++i) {
    uint32_t f = m->vf[a].items[i];
    for (int k = 0; k < 3; ++k) ++m->vversion[m->f[f][k]];
    if (!grid_insert(m, f)) return -1;
  }
  return 1;
}

static int simplify(hmesh *m, size_t target) {
  heap h = {0};
  int rc = 0;
  for (uint32_t v = 0; v < m->nv && rc == 0; ++v)
    if (!push_vertex_edges(m, &h, v)) rc = -1;
  while (rc == 0 && h.count && m->live_faces > target) {
    cand c = heap_pop(&h);
    if (c.va != m->vversion[c.a] || c.vb != m->vversion[c.b]) continue;
    if (!m->vf[c.a].count || !m->vf[c.b].count) continue;
    double q[10];
    for (int k = 0; k < 10; ++k) q[k] = m->q[c.a][k] + m->q[c.b][k];
    hv3 mid = vmid(m->p[c.a], m->p[c.b]);
    hv3 trials[4] = {quadric_min(q, mid), mid, m->p[c.a], m->p[c.b]};
    /* Try positions by quadric cost. */
    int order[4] = {0, 1, 2, 3};
    double cost[4];
    for (int k = 0; k < 4; ++k) cost[k] = quadric_eval(q, trials[k]);
    for (int i = 1; i < 4; ++i)
      for (int j = i; j > 0 && cost[order[j]] < cost[order[j - 1]]; --j) {
        int t = order[j]; order[j] = order[j - 1]; order[j - 1] = t;
      }
    int done = 0;
    for (int k = 0; k < 4 && !done; ++k) {
      done = try_collapse(m, c.a, c.b, trials[order[k]]);
      if (done < 0) rc = -1;
    }
    if (done > 0) {
      ++m->res->collapses;
      /* The collapse bumped the version of every vertex in a's star, which
       * invalidates their queued edges: queue the whole ring again. */
      uint32_t ring[512];
      size_t nring = 0;
      ring[nring++] = c.a;
      for (uint32_t i = 0; i < m->vf[c.a].count; ++i)
        for (int k = 0; k < 3; ++k) {
          uint32_t w = m->f[m->vf[c.a].items[i]][k];
          bool seen = false;
          for (size_t j = 0; j < nring && !seen; ++j) seen = ring[j] == w;
          if (!seen && nring < 512) ring[nring++] = w;
        }
      for (size_t j = 0; j < nring && rc == 0; ++j)
        if (!push_vertex_edges(m, &h, ring[j])) rc = -1;
    }
  }
  free(h.items);
  return rc;
}

/* ------------------------------------------------------------------------ */
/* Tidy: flips and distance-preserving tangential smoothing                   */
/* ------------------------------------------------------------------------ */

static double face_min_quality_after(hv3 a, hv3 b, hv3 c, hv3 d) {
  return fmin(tri_quality(a, b, c), tri_quality(a, c, d));
}

static int tidy_flips(hmesh *m) {
  size_t flips = 0;
  for (uint32_t f = 0; f < m->nf; ++f) {
    if (!m->alive[f]) continue;
    for (int k = 0; k < 3; ++k) {
      uint32_t a = m->f[f][k], b = m->f[f][(k + 1) % 3], c = m->f[f][(k + 2) % 3];
      /* Neighbour across (a,b): contains b,a in that order. */
      uint32_t g = UINT32_MAX, d = 0;
      for (uint32_t i = 0; i < m->vf[a].count; ++i) {
        uint32_t h = m->vf[a].items[i];
        if (h == f) continue;
        for (int j = 0; j < 3; ++j)
          if (m->f[h][j] == b && m->f[h][(j + 1) % 3] == a) { g = h; d = m->f[h][(j + 2) % 3]; }
      }
      if (g == UINT32_MAX || c == d) continue;
      /* Edge c-d must not exist. */
      bool exists = false;
      for (uint32_t i = 0; i < m->vf[c].count && !exists; ++i) {
        uint32_t h = m->vf[c].items[i];
        exists = m->f[h][0] == d || m->f[h][1] == d || m->f[h][2] == d;
      }
      if (exists) continue;
      hv3 pa = m->p[a], pb = m->p[b], pc = m->p[c], pd = m->p[d];
      hv3 n1 = vcross(vsub(pb, pa), vsub(pc, pa)), n2 = vcross(vsub(pa, pb), vsub(pd, pb));
      double l1 = sqrt(vdot(n1, n1)), l2 = sqrt(vdot(n2, n2));
      if (!(l1 > 0 && l2 > 0) || vdot(n1, n2) < 0.98480775301220806 * l1 * l2) continue; /* 10 deg */
      double before = fmin(tri_quality(pa, pb, pc), tri_quality(pb, pa, pd));
      /* New faces (c,a,d) and (d,b,c). */
      double after = fmin(tri_quality(pc, pa, pd), tri_quality(pd, pb, pc));
      (void)face_min_quality_after;
      if (!(after > before * 1.05)) continue;
      hv3 t1[3] = {pc, pa, pd}, t2[3] = {pd, pb, pc};
      hv3 m1 = vcross(vsub(t1[1], t1[0]), vsub(t1[2], t1[0])), m2 = vcross(vsub(t2[1], t2[0]), vsub(t2[2], t2[0]));
      if (vdot(m1, n1) <= 0 || vdot(m2, n1) <= 0) continue;
      uint32_t skip[2] = {f, g};
      uint32_t i1[3] = {c, a, d}, i2[3] = {d, b, c};
      if (!tri_distance_ok(m, t1) || !tri_distance_ok(m, t2)) continue;
      if (hits_any(m, t1, i1, skip, 2) || hits_any(m, t2, i2, skip, 2)) continue;
      /* Apply: f = (c,a,d), g = (d,b,c). */
      ulist_remove(&m->vf[b], f);
      ulist_remove(&m->vf[a], g);
      m->f[f][0] = c; m->f[f][1] = a; m->f[f][2] = d;
      m->f[g][0] = d; m->f[g][1] = b; m->f[g][2] = c;
      if (!ulist_push(&m->vf[d], f) || !ulist_push(&m->vf[c], g)) return -1;
      if (!grid_insert(m, f) || !grid_insert(m, g)) return -1;
      ++flips;
      break;
    }
  }
  m->res->flips += flips;
  return flips ? 1 : 0;
}

static int tidy_smooth(hmesh *m) {
  size_t moves = 0;
  for (uint32_t v = 0; v < m->nv; ++v) {
    ulist *l = &m->vf[v];
    if (l->count < 3) continue;
    hv3 n = v3(0, 0, 0), c = v3(0, 0, 0);
    double wsum = 0;
    bool smooth = true;
    hv3 n0 = v3(0, 0, 0);
    for (uint32_t i = 0; i < l->count; ++i) {
      uint32_t f = l->items[i];
      hv3 t[3];
      tri_points(m, f, t);
      hv3 fn = vcross(vsub(t[1], t[0]), vsub(t[2], t[0]));
      double len = sqrt(vdot(fn, fn));
      if (!(len > 0)) { smooth = false; break; }
      fn = vscale(fn, 1.0 / len);
      if (i == 0) n0 = fn;
      else if (vdot(fn, n0) < 0.90630778703664994) smooth = false; /* 25 deg cone */
      n = vadd(n, fn);
      for (int k = 0; k < 3; ++k)
        if (m->f[f][k] != v) { c = vadd(c, t[k]); wsum += 1; }
    }
    if (!smooth || !(wsum > 0)) continue;
    double nl = sqrt(vdot(n, n));
    if (!(nl > 0)) continue;
    n = vscale(n, 1.0 / nl);
    c = vscale(c, 1.0 / wsum);
    hv3 p = m->p[v], delta = vsub(c, p);
    delta = vsub(delta, vscale(n, vdot(delta, n)));
    hv3 q = vadd(p, vscale(delta, 0.5));
    /* Keep the distance to the input: one Newton step along the normal. */
    double d0 = source_distance(m, p), d1 = source_distance(m, q);
    if (!(d0 == d0) || !(d1 == d1)) continue;
    q = vadd(q, vscale(n, d0 - d1));
    if (!point_ok(m, q)) continue;
    /* Checks on the star. */
    bool ok = true;
    for (uint32_t i = 0; i < l->count && ok; ++i) {
      uint32_t f = l->items[i];
      hv3 told[3], tnew[3];
      uint32_t ids[3];
      for (int k = 0; k < 3; ++k) {
        uint32_t w = m->f[f][k];
        told[k] = m->p[w];
        tnew[k] = w == v ? q : m->p[w];
        ids[k] = w;
      }
      hv3 a0 = vcross(vsub(told[1], told[0]), vsub(told[2], told[0]));
      hv3 a1 = vcross(vsub(tnew[1], tnew[0]), vsub(tnew[2], tnew[0]));
      double l0 = sqrt(vdot(a0, a0)), l1 = sqrt(vdot(a1, a1));
      if (!(l1 > 0) || vdot(a0, a1) < 0.9 * l0 * l1) ok = false;
      else if (tri_quality(tnew[0], tnew[1], tnew[2]) < fmin(m->min_quality, tri_quality(told[0], told[1], told[2])))
        ok = false;
      else if (!tri_distance_ok(m, tnew)) ok = false;
      else if (hits_any(m, tnew, ids, l->items, l->count)) ok = false;
    }
    if (!ok) continue;
    m->p[v] = q;
    for (uint32_t i = 0; i < l->count; ++i)
      if (!grid_insert(m, l->items[i])) return -1;
    ++moves;
  }
  m->res->moves += moves;
  return moves ? 1 : 0;
}

/* ------------------------------------------------------------------------ */
/* Whole-mesh checks                                                         */
/* ------------------------------------------------------------------------ */

typedef struct {
  uint32_t a, b;
} hedge;

static int hedge_cmp(const void *x, const void *y) {
  const hedge *p = (const hedge *)x, *q = (const hedge *)y;
  if (p->a != q->a) return p->a < q->a ? -1 : 1;
  if (p->b != q->b) return p->b < q->b ? -1 : 1;
  return 0;
}

bool tvdb_mesh_is_watertight(const tvdb_triangle_mesh *mesh) {
  if (!mesh || !mesh->face_count) return false;
  size_t n = 3 * mesh->face_count;
  hedge *e = (hedge *)malloc(n * sizeof(hedge));
  if (!e) return false;
  for (size_t i = 0; i < mesh->face_count; ++i) {
    uint32_t v[3] = {mesh->faces[i].v0, mesh->faces[i].v1, mesh->faces[i].v2};
    for (int k = 0; k < 3; ++k) e[3 * i + k] = (hedge){v[k], v[(k + 1) % 3]};
  }
  qsort(e, n, sizeof(hedge), hedge_cmp);
  bool ok = true;
  for (size_t i = 0; i < n && ok; ++i) {
    if (i + 1 < n && !hedge_cmp(&e[i], &e[i + 1])) ok = false; /* repeated directed edge */
    hedge r = {e[i].b, e[i].a};
    ok = ok && bsearch(&r, e, n, sizeof(hedge), hedge_cmp) != NULL;
  }
  free(e);
  return ok;
}

static void mesh_bounds(const hv3 *p, size_t n, double lo[3], double hi[3]) {
  for (int k = 0; k < 3; ++k) { lo[k] = DBL_MAX; hi[k] = -DBL_MAX; }
  for (size_t i = 0; i < n; ++i) {
    double c[3] = {p[i].x, p[i].y, p[i].z};
    for (int k = 0; k < 3; ++k) { lo[k] = fmin(lo[k], c[k]); hi[k] = fmax(hi[k], c[k]); }
  }
}

static void hmesh_free(hmesh *m) {
  if (m->vf)
    for (size_t i = 0; i < m->nv; ++i) free(m->vf[i].items);
  for (size_t i = 0; i < m->cell_cap; ++i) free(m->cells[i].faces.items);
  free(m->cells);
  free(m->vf);
  free(m->p);
  free(m->f);
  free(m->alive);
  free(m->fstamp);
  free(m->vversion);
  free(m->q);
  memset(m, 0, sizeof(*m));
}

static bool hmesh_init(hmesh *m, const tvdb_triangle_mesh *src, double cell_hint) {
  m->nv = src->vertex_count;
  m->nf = src->face_count;
  m->p = (hv3 *)malloc(m->nv * sizeof(hv3));
  m->f = (uint32_t(*)[3])malloc(m->nf * sizeof(*m->f));
  m->alive = (unsigned char *)malloc(m->nf);
  m->fstamp = (uint32_t *)calloc(m->nf, sizeof(uint32_t));
  m->vf = (ulist *)calloc(m->nv, sizeof(ulist));
  m->vversion = (uint32_t *)calloc(m->nv, sizeof(uint32_t));
  m->q = (double(*)[10])calloc(m->nv, sizeof(*m->q));
  if (!m->p || !m->f || !m->alive || !m->fstamp || !m->vf || !m->vversion || !m->q) return false;
  for (size_t i = 0; i < m->nv; ++i)
    m->p[i] = v3(src->vertices[i].x, src->vertices[i].y, src->vertices[i].z);
  for (size_t i = 0; i < m->nf; ++i) {
    m->f[i][0] = src->faces[i].v0;
    m->f[i][1] = src->faces[i].v1;
    m->f[i][2] = src->faces[i].v2;
    m->alive[i] = 1;
    for (int k = 0; k < 3; ++k)
      if (!ulist_push(&m->vf[m->f[i][k]], (uint32_t)i)) return false;
    hv3 t[3];
    tri_points(m, (uint32_t)i, t);
    hv3 n = vcross(vsub(t[1], t[0]), vsub(t[2], t[0]));
    double len = sqrt(vdot(n, n));
    if (len > 0) {
      hv3 u = vscale(n, 1.0 / len);
      double w = 0.5 * len; /* area weight */
      for (int k = 0; k < 3; ++k) quadric_add_plane(m->q[m->f[i][k]], u, -vdot(u, t[0]), w);
    }
  }
  m->live_faces = m->nf;
  double lo[3], hi[3];
  mesh_bounds(m->p, m->nv, lo, hi);
  for (int k = 0; k < 3; ++k) m->origin[k] = lo[k];
  m->cell = cell_hint;
  for (uint32_t i = 0; i < m->nf; ++i)
    if (!grid_insert(m, i)) return false;
  return true;
}

size_t tvdb_mesh_count_self_intersections(const tvdb_triangle_mesh *mesh) {
  if (!mesh || !mesh->face_count) return 0;
  hmesh m;
  memset(&m, 0, sizeof(m));
  double lo[3], hi[3];
  hv3 *tmp = (hv3 *)malloc(mesh->vertex_count * sizeof(hv3));
  if (!tmp) return SIZE_MAX;
  for (size_t i = 0; i < mesh->vertex_count; ++i)
    tmp[i] = v3(mesh->vertices[i].x, mesh->vertices[i].y, mesh->vertices[i].z);
  mesh_bounds(tmp, mesh->vertex_count, lo, hi);
  free(tmp);
  double diag = sqrt((hi[0] - lo[0]) * (hi[0] - lo[0]) + (hi[1] - lo[1]) * (hi[1] - lo[1]) +
                     (hi[2] - lo[2]) * (hi[2] - lo[2]));
  double cell = fmax(diag / 64.0, 1e-12);
  if (!hmesh_init(&m, mesh, cell)) {
    hmesh_free(&m);
    return SIZE_MAX;
  }
  size_t count = 0;
  for (uint32_t f = 0; f < m.nf; ++f) {
    hv3 t[3];
    tri_points(&m, f, t);
    uint32_t skip[1] = {f};
    /* Count each pair once: hide faces with a smaller index. */
    m.alive[f] = 0;
    if (hits_any(&m, t, m.f[f], skip, 1)) ++count;
  }
  hmesh_free(&m);
  return count;
}

/* Split non-manifold edges left by the extraction. Around each vertex the
 * incident faces are grouped into fans connected through edges that have
 * exactly one face on each side; a vertex with several fans gets one copy
 * per extra fan, and every copy moves `nudge` along its fan's mean normal
 * (outward, away from the input) so the separated sheets do not touch.
 * Returns the number of vertex copies made. */
static int edge_key_cmp(const void *x, const void *y) {
  const uint64_t *a = (const uint64_t *)x, *b = (const uint64_t *)y;
  return a[0] < b[0] ? -1 : a[0] > b[0];
}

static size_t edge_use(const uint64_t *keys, size_t n, uint32_t a, uint32_t b) {
  uint64_t k = a < b ? ((uint64_t)a << 32 | b) : ((uint64_t)b << 32 | a);
  size_t lo = 0, hi = n;
  while (lo < hi) {
    size_t mid = (lo + hi) / 2;
    if (keys[mid] < k) lo = mid + 1; else hi = mid;
  }
  size_t c = 0;
  while (lo + c < n && keys[lo + c] == k) ++c;
  return c;
}

static long split_nonmanifold(tvdb_triangle_mesh *m, double nudge) {
  size_t nf = m->face_count, nv = m->vertex_count;
  uint64_t *keys = (uint64_t *)malloc(3 * nf * sizeof(uint64_t));
  uint32_t *off = (uint32_t *)calloc(nv + 1, sizeof(uint32_t));
  uint32_t *inc = (uint32_t *)malloc(3 * nf * sizeof(uint32_t));
  if (!keys || !off || !inc) { free(keys); free(off); free(inc); return -1; }
  for (size_t i = 0; i < nf; ++i) {
    uint32_t v[3] = {m->faces[i].v0, m->faces[i].v1, m->faces[i].v2};
    for (int k = 0; k < 3; ++k) {
      uint32_t a = v[k], b = v[(k + 1) % 3];
      keys[3 * i + k] = a < b ? ((uint64_t)a << 32 | b) : ((uint64_t)b << 32 | a);
      ++off[v[k] + 1];
    }
  }
  qsort(keys, 3 * nf, sizeof(uint64_t), edge_key_cmp);
  for (size_t v = 0; v < nv; ++v) off[v + 1] += off[v];
  uint32_t *fill = (uint32_t *)malloc((nv + 1) * sizeof(uint32_t));
  if (!fill) { free(keys); free(off); free(inc); return -1; }
  memcpy(fill, off, (nv + 1) * sizeof(uint32_t));
  for (size_t i = 0; i < nf; ++i) {
    inc[fill[m->faces[i].v0]++] = (uint32_t)i;
    inc[fill[m->faces[i].v1]++] = (uint32_t)i;
    inc[fill[m->faces[i].v2]++] = (uint32_t)i;
  }
  free(fill);
  long copies = 0;
  /* Fans are computed on the original connectivity; replacements (per face
   * corner) are applied after the scan so later vertices see unchanged ids. */
  uint32_t *repl = (uint32_t *)malloc(3 * nf * sizeof(uint32_t));
  if (!repl) { free(keys); free(off); free(inc); return -1; }
  for (size_t i = 0; i < 3 * nf; ++i) repl[i] = UINT32_MAX;
  for (size_t v = 0; v < nv; ++v) {
    uint32_t lo = off[v], hi = off[v + 1], n = hi - lo;
    bool bad = false;
    for (uint32_t i = lo; i < hi && !bad; ++i) {
      tvdb_triangle f = m->faces[inc[i]];
      uint32_t w[3] = {f.v0, f.v1, f.v2};
      for (int k = 0; k < 3; ++k)
        if (w[k] != v && edge_use(keys, 3 * nf, (uint32_t)v, w[k]) != 2) bad = true;
    }
    if (!bad || n > 256) continue;
    /* Fans: union faces sharing a manifold edge (v, x). */
    uint32_t fan[256];
    for (uint32_t i = 0; i < n; ++i) fan[i] = i;
    for (uint32_t i = 0; i < n; ++i)
      for (uint32_t j = i + 1; j < n; ++j) {
        tvdb_triangle f = m->faces[inc[lo + i]], g = m->faces[inc[lo + j]];
        uint32_t a[3] = {f.v0, f.v1, f.v2}, b[3] = {g.v0, g.v1, g.v2};
        for (int x = 0; x < 3; ++x)
          for (int y = 0; y < 3; ++y)
            if (a[x] == b[y] && a[x] != v && edge_use(keys, 3 * nf, (uint32_t)v, a[x]) == 2) {
              uint32_t r = fan[i], t = fan[j];
              while (fan[r] != r) r = fan[r];
              while (fan[t] != t) t = fan[t];
              if (r != t) fan[r < t ? t : r] = r < t ? r : t;
            }
      }
    for (uint32_t i = 0; i < n; ++i) {
      uint32_t r = fan[i];
      while (fan[r] != r) r = fan[r];
      fan[i] = r;
    }
    /* Each fan (by root) gets its own vertex; root fan 0 keeps v. */
    const tvdb_vec3f p0 = m->vertices[v];
    for (uint32_t root = 0; root < n; ++root) {
      bool exists = false;
      for (uint32_t i = 0; i < n && !exists; ++i) exists = fan[i] == root;
      if (!exists) continue;
      hv3 nsum = v3(0, 0, 0);
      for (uint32_t i = 0; i < n; ++i) {
        if (fan[i] != root) continue;
        tvdb_triangle f = m->faces[inc[lo + i]];
        hv3 a = v3(m->vertices[f.v0].x, m->vertices[f.v0].y, m->vertices[f.v0].z);
        hv3 b = v3(m->vertices[f.v1].x, m->vertices[f.v1].y, m->vertices[f.v1].z);
        hv3 c = v3(m->vertices[f.v2].x, m->vertices[f.v2].y, m->vertices[f.v2].z);
        nsum = vadd(nsum, vcross(vsub(b, a), vsub(c, a)));
      }
      double len = sqrt(vdot(nsum, nsum));
      hv3 dir = len > 0 ? vscale(nsum, nudge / len) : v3(0, 0, 0);
      uint32_t target = (uint32_t)v;
      if (root != fan[0]) {
        if (m->vertex_count == m->vertex_capacity) {
          size_t cap = m->vertex_capacity ? 2 * m->vertex_capacity : 64;
          tvdb_vec3f *nvb = (tvdb_vec3f *)realloc(m->vertices, cap * sizeof(tvdb_vec3f));
          if (!nvb) { free(keys); free(off); free(inc); free(repl); return -1; }
          m->vertices = nvb;
          m->vertex_capacity = cap;
        }
        target = (uint32_t)m->vertex_count++;
        m->vertices[target] = p0;
        ++copies;
        for (uint32_t i = 0; i < n; ++i) {
          if (fan[i] != root) continue;
          uint32_t fi = inc[lo + i];
          tvdb_triangle f = m->faces[fi];
          if (f.v0 == v) repl[3 * fi + 0] = target;
          if (f.v1 == v) repl[3 * fi + 1] = target;
          if (f.v2 == v) repl[3 * fi + 2] = target;
        }
      }
      m->vertices[target].x += (float)dir.x;
      m->vertices[target].y += (float)dir.y;
      m->vertices[target].z += (float)dir.z;
    }
  }
  for (size_t i = 0; i < nf; ++i) {
    if (repl[3 * i + 0] != UINT32_MAX) m->faces[i].v0 = repl[3 * i + 0];
    if (repl[3 * i + 1] != UINT32_MAX) m->faces[i].v1 = repl[3 * i + 1];
    if (repl[3 * i + 2] != UINT32_MAX) m->faces[i].v2 = repl[3 * i + 2];
  }
  free(repl);
  free(keys);
  free(off);
  free(inc);
  return copies;
}

/* Drop shells (connected components) that lie inside another shell. Each
 * shell is tested at one vertex against every other shell's winding number.
 * Only up to 256 shells are examined; beyond that the mesh is kept as is. */
static uint32_t uf_find(uint32_t *parent, uint32_t v) {
  while (parent[v] != v) {
    parent[v] = parent[parent[v]];
    v = parent[v];
  }
  return v;
}

static tvdb_status_t drop_nested_shells(tvdb_triangle_mesh *m, size_t *dropped, tvdb_error_t *err) {
  *dropped = 0;
  size_t nv = m->vertex_count, nf = m->face_count;
  uint32_t *parent = (uint32_t *)malloc((nv ? nv : 1) * sizeof(uint32_t));
  uint32_t *label = (uint32_t *)malloc((nv ? nv : 1) * sizeof(uint32_t));
  if (!parent || !label) {
    free(parent);
    free(label);
    return tvdb_tree_error(err, TVDB_ERROR_OUT_OF_MEMORY, "hull: out of memory");
  }
  for (size_t i = 0; i < nv; ++i) parent[i] = (uint32_t)i;
  for (size_t i = 0; i < nf; ++i) {
    uint32_t a = uf_find(parent, m->faces[i].v0), b = uf_find(parent, m->faces[i].v1),
             c = uf_find(parent, m->faces[i].v2);
    if (a != b) parent[a < b ? b : a] = a < b ? a : b;
    a = uf_find(parent, a);
    c = uf_find(parent, c);
    if (a != c) parent[a < c ? c : a] = a < c ? a : c;
  }
  size_t shells = 0;
  for (size_t i = 0; i < nv; ++i) label[i] = UINT32_MAX;
  uint32_t roots[256], probe[256];
  for (size_t i = 0; i < nf; ++i) {
    uint32_t r = uf_find(parent, m->faces[i].v0);
    if (label[r] != UINT32_MAX) continue;
    if (shells == 256) { shells = 257; break; }
    label[r] = (uint32_t)shells;
    roots[shells] = r;
    probe[shells] = m->faces[i].v0;
    ++shells;
  }
  tvdb_status_t st = TVDB_OK;
  if (shells > 1 && shells <= 256) {
    bool drop[256] = {false};
    for (size_t s = 0; s < shells && st == TVDB_OK; ++s) {
      /* Winding number of shell s at every other shell's probe vertex. */
      tvdb_triangle_mesh one;
      tvdb_triangle_mesh_init(&one);
      one.vertices = m->vertices;
      one.vertex_count = nv;
      one.faces = (tvdb_triangle *)malloc(nf * sizeof(tvdb_triangle));
      if (!one.faces) { st = tvdb_tree_error(err, TVDB_ERROR_OUT_OF_MEMORY, "hull: out of memory"); break; }
      for (size_t i = 0; i < nf; ++i)
        if (label[uf_find(parent, m->faces[i].v0)] == s) one.faces[one.face_count++] = m->faces[i];
      tvdb_winding_t *w = NULL;
      st = tvdb_winding_create(&one, TVDB_WINDING_EXACT, &w, err);
      free(one.faces);
      if (st != TVDB_OK) break;
      for (size_t t = 0; t < shells; ++t) {
        if (t == s) continue;
        tvdb_vec3f v = m->vertices[probe[t]];
        double q[3] = {v.x, v.y, v.z};
        double wn = tvdb_winding_eval(w, q);
        if (fabs(wn) >= 0.5) drop[t] = true;
      }
      tvdb_winding_destroy(w);
    }
    if (st == TVDB_OK) {
      size_t k = 0;
      for (size_t i = 0; i < nf; ++i)
        if (!drop[label[uf_find(parent, m->faces[i].v0)]]) m->faces[k++] = m->faces[i];
      m->face_count = k;
      for (size_t s = 0; s < shells; ++s) *dropped += drop[s];
    }
  }
  (void)roots;
  free(parent);
  free(label);
  return st;
}

/* ------------------------------------------------------------------------ */
/* Pipeline                                                                  */
/* ------------------------------------------------------------------------ */

void tvdb_hull_options_default(tvdb_hull_options_t *o) {
  if (!o) return;
  memset(o, 0, sizeof(*o));
  o->voxel_size = 0.05f;
  o->enclose = true;
}

static tvdb_status_t hull_error(tvdb_error_t *err, tvdb_status_t st, const char *msg) {
  return tvdb_tree_error(err, st, msg);
}

tvdb_status_t tvdb_mesh_hull_ex(const tvdb_triangle_mesh *mesh, const tvdb_hull_options_t *options,
                                tvdb_thread_pool_t *pool, tvdb_triangle_mesh *out,
                                tvdb_hull_result_t *result, tvdb_error_t *err) {
  if (!mesh || !options || !out || !mesh->face_count)
    return hull_error(err, TVDB_ERROR_INVALID_ARGUMENT, "hull: invalid argument");
  if (!(options->voxel_size > 0) || options->offset < 0)
    return hull_error(err, TVDB_ERROR_INVALID_ARGUMENT, "hull: voxel_size must be > 0 and offset >= 0");
  tvdb_hull_result_t local;
  tvdb_hull_result_t *res = result ? result : &local;
  memset(res, 0, sizeof(*res));
  const double voxel = options->voxel_size;
  /* A surface point can be sqrt(3)/2 voxel from the nearest sample, so a
   * smaller offset can miss thin sheets between samples. */
  const double offset = options->offset > 0 ? options->offset : voxel;

  /* 1-2. Level set and watertight extraction at the offset. */
  tvdb_remesh_options_t ro;
  tvdb_remesh_options_default(&ro);
  ro.voxel_size = options->voxel_size;
  ro.isovalue = (float)offset;
  ro.exterior_width = (float)(offset + 3.0 * voxel);
  ro.interior_width = (float)(3.0 * voxel);
  ro.max_voxels = options->max_voxels;
  ro.max_cells = options->max_cells;
  ro.extraction = TVDB_REMESH_EXTRACT_DMC1;
  bool unsigned_mode = options->sign == TVDB_HULL_SIGN_UNSIGNED ||
                       (options->sign == TVDB_HULL_SIGN_AUTO && !tvdb_mesh_is_watertight(mesh));
  if (unsigned_mode) ro.flags |= TVDB_REMESH_FLAG_UNSIGNED;
  res->unsigned_distance = unsigned_mode;
  tvdb_triangle_mesh extracted;
  tvdb_triangle_mesh_init(&extracted);
  tvdb_remesh_result_t rr;
  memset(&rr, 0, sizeof(rr));
  tvdb_status_t st = tvdb_mesh_remesh_triangles_ex(mesh, &ro, pool, &extracted, &rr, err);
  if (st != TVDB_OK) return st;
  /* DMC-1 can join two sheets of the offset surface along an edge where
   * they nearly touch (a non-manifold edge). A slightly larger isovalue
   * moves the sheets apart at the sample positions; retry deterministically. */
  for (unsigned k = 1; k <= 4 && !tvdb_mesh_is_watertight(&extracted); ++k) {
    ro.isovalue = (float)(offset * (1.0 + 0.02 * k));
    ro.exterior_width = (float)(ro.isovalue + 3.0 * voxel);
    st = tvdb_mesh_remesh_triangles_ex(mesh, &ro, pool, &extracted, &rr, err);
    if (st != TVDB_OK) {
      tvdb_triangle_mesh_free(&extracted);
      return st;
    }
    res->extraction_retries = k;
  }
  if (!tvdb_mesh_is_watertight(&extracted)) {
    long copies = split_nonmanifold(&extracted, 0.05 * voxel);
    if (copies < 0) {
      tvdb_triangle_mesh_free(&extracted);
      return hull_error(err, TVDB_ERROR_OUT_OF_MEMORY, "hull: out of memory");
    }
    res->split_vertices = (size_t)copies;
  }
  if (unsigned_mode) {
    st = drop_nested_shells(&extracted, &res->dropped_shells, err);
    if (st != TVDB_OK) {
      tvdb_triangle_mesh_free(&extracted);
      return st;
    }
  }
  res->level_set_voxels = rr.level_set_voxels;
  res->extracted_faces = extracted.face_count;

  /* Source queries. */
  tvdb_mesh_sdf_t *sdf = NULL;
  tvdb_winding_t *winding = NULL;
  st = tvdb_mesh_sdf_create(mesh, &sdf, err);
  if (st == TVDB_OK) st = tvdb_winding_create(mesh, TVDB_WINDING_FAST, &winding, err);
  hmesh m, src;
  memset(&m, 0, sizeof(m));
  memset(&src, 0, sizeof(src));
  if (st == TVDB_OK) {
    double lo[3], hi[3];
    hv3 *tmp = (hv3 *)malloc(extracted.vertex_count * sizeof(hv3));
    if (!tmp) st = hull_error(err, TVDB_ERROR_OUT_OF_MEMORY, "hull: out of memory");
    else {
      for (size_t i = 0; i < extracted.vertex_count; ++i)
        tmp[i] = v3(extracted.vertices[i].x, extracted.vertices[i].y, extracted.vertices[i].z);
      mesh_bounds(tmp, extracted.vertex_count, lo, hi);
      free(tmp);
      double diag = sqrt((hi[0] - lo[0]) * (hi[0] - lo[0]) + (hi[1] - lo[1]) * (hi[1] - lo[1]) +
                         (hi[2] - lo[2]) * (hi[2] - lo[2]));
      /* Cells about the size of the simplified faces, never below 2 voxels. */
      double cell = fmax(2.0 * voxel, diag / 48.0);
      if (!hmesh_init(&m, &extracted, cell)) st = hull_error(err, TVDB_ERROR_OUT_OF_MEMORY, "hull: out of memory");
      else if (options->enclose && !hmesh_init(&src, mesh, cell))
        st = hull_error(err, TVDB_ERROR_OUT_OF_MEMORY, "hull: out of memory");
    }
  }
  tvdb_triangle_mesh_free(&extracted);
  if (st == TVDB_OK) {
    m.sdf = sdf;
    m.winding = winding;
    m.voxel = voxel;
    m.offset = offset;
    m.max_error = options->max_error > 0 ? options->max_error : 2.0 * voxel;
    m.min_clearance = options->min_clearance > 0 ? options->min_clearance : 0.25 * offset;
    m.min_quality = options->min_quality > 0 ? options->min_quality : 0.1;
    m.enclose = options->enclose;
    m.unsigned_mode = unsigned_mode;
    m.source_grid = options->enclose ? &src : NULL;
    m.res = res;
    /* 3. Simplify. */
    if (options->target_faces && simplify(&m, options->target_faces) < 0)
      st = hull_error(err, TVDB_ERROR_OUT_OF_MEMORY, "hull: out of memory");
    /* 4. Tidy. */
    unsigned rounds = options->tidy_rounds ? options->tidy_rounds : 4;
    for (unsigned r = 0; st == TVDB_OK && !options->no_tidy && r < rounds; ++r) {
      int a = tidy_flips(&m), b = tidy_smooth(&m);
      if (a < 0 || b < 0) st = hull_error(err, TVDB_ERROR_OUT_OF_MEMORY, "hull: out of memory");
      if (!a && !b) break;
    }
  }
  /* Compact into the output. */
  if (st == TVDB_OK) {
    uint32_t *remap = (uint32_t *)malloc(m.nv * sizeof(uint32_t));
    tvdb_triangle_mesh r;
    tvdb_triangle_mesh_init(&r);
    r.vertices = (tvdb_vec3f *)malloc(m.nv * sizeof(tvdb_vec3f));
    r.faces = (tvdb_triangle *)malloc(m.live_faces * sizeof(tvdb_triangle) + 1);
    if (!remap || !r.vertices || !r.faces) {
      free(remap);
      tvdb_triangle_mesh_free(&r);
      st = hull_error(err, TVDB_ERROR_OUT_OF_MEMORY, "hull: out of memory");
    } else {
      for (size_t i = 0; i < m.nv; ++i) remap[i] = UINT32_MAX;
      for (uint32_t f = 0; f < m.nf; ++f) {
        if (!m.alive[f]) continue;
        uint32_t v[3];
        for (int k = 0; k < 3; ++k) {
          uint32_t w = m.f[f][k];
          if (remap[w] == UINT32_MAX) {
            remap[w] = (uint32_t)r.vertex_count;
            r.vertices[r.vertex_count++] = (tvdb_vec3f){(float)m.p[w].x, (float)m.p[w].y, (float)m.p[w].z};
          }
          v[k] = remap[w];
        }
        r.faces[r.face_count++] = (tvdb_triangle){v[0], v[1], v[2]};
      }
      r.vertex_capacity = m.nv;
      r.face_capacity = m.live_faces;
      free(remap);
      /* Final checks and distance range (vertices and face centroids). */
      res->faces = r.face_count;
      res->watertight = tvdb_mesh_is_watertight(&r);
      res->self_intersections = tvdb_mesh_count_self_intersections(&r);
      res->max_distance = -DBL_MAX;
      res->min_distance = DBL_MAX;
      for (size_t i = 0; i < r.face_count; ++i) {
        hv3 c = v3(0, 0, 0);
        uint32_t v[3] = {r.faces[i].v0, r.faces[i].v1, r.faces[i].v2};
        for (int k = 0; k < 3; ++k) c = vadd(c, v3(r.vertices[v[k]].x, r.vertices[v[k]].y, r.vertices[v[k]].z));
        double d = source_distance(&m, vscale(c, 1.0 / 3.0));
        if (d == d) {
          res->max_distance = fmax(res->max_distance, d);
          res->min_distance = fmin(res->min_distance, d);
        }
      }
      tvdb_triangle_mesh_free(out);
      *out = r;
    }
  }
  hmesh_free(&m);
  hmesh_free(&src);
  tvdb_mesh_sdf_destroy(sdf);
  tvdb_winding_destroy(winding);
  return st;
}
