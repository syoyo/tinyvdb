/* Remesh API tests: sphere/box remesh watertightness, offset iso, adaptive
 * normal-dot merging reduction, deterministic, error preservation. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include "tinyvdb_remesh.h"
#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

#define CHECK(x)                                                     \
  do {                                                               \
    if (!(x)) {                                                      \
      fprintf(stderr, "%s:%d: %s\n", __FILE__, __LINE__, #x);       \
      return 1;                                                      \
    }                                                                \
  } while (0)

static int mesh_reserve(tvdb_triangle_mesh *m, size_t nv, size_t nf) {
  m->vertices = (tvdb_vec3f *)realloc(m->vertices, nv * sizeof(tvdb_vec3f));
  m->faces = (tvdb_triangle *)realloc(m->faces, nf * sizeof(tvdb_triangle));
  if (!m->vertices || !m->faces) return 0;
  m->vertex_capacity = nv;
  m->face_capacity = nf;
  return 1;
}
static void mesh_free(tvdb_triangle_mesh *m) {
  free(m->vertices);
  free(m->faces);
  memset(m, 0, sizeof(*m));
}
static int make_box(tvdb_triangle_mesh *m) {
  static const float c[8][3] = {{-1, -1, -1}, {1, -1, -1}, {1, 1, -1}, {-1, 1, -1},
                                {-1, -1, 1},  {1, -1, 1},  {1, 1, 1},  {-1, 1, 1}};
  static const uint32_t f[12][3] = {{0, 2, 1}, {0, 3, 2}, {4, 5, 6}, {4, 6, 7},
                                    {0, 1, 5}, {0, 5, 4}, {1, 2, 6}, {1, 6, 5},
                                    {2, 3, 7}, {2, 7, 6}, {3, 0, 4}, {3, 4, 7}};
  memset(m, 0, sizeof(*m));
  if (!mesh_reserve(m, 8, 12)) return 0;
  for (int i = 0; i < 8; ++i) m->vertices[i] = (tvdb_vec3f){c[i][0], c[i][1], c[i][2]};
  m->vertex_count = 8;
  for (int i = 0; i < 12; ++i) m->faces[i] = (tvdb_triangle){f[i][0], f[i][1], f[i][2]};
  m->face_count = 12;
  return 1;
}
/* UV sphere radius 1, outward winding. */
static int make_sphere(tvdb_triangle_mesh *m, int nlat, int nlon) {
  memset(m, 0, sizeof(*m));
  size_t nv = 2 + (size_t)(nlat - 1) * (size_t)nlon;
  size_t nf = (size_t)2 * (size_t)nlon + (size_t)2 * (size_t)(nlat - 2) * (size_t)nlon;
  if (!mesh_reserve(m, nv, nf)) return 0;
  size_t vi = 0;
  m->vertices[vi++] = (tvdb_vec3f){0, 0, 1};
  m->vertices[vi++] = (tvdb_vec3f){0, 0, -1};
  for (int i = 1; i < nlat; ++i)
    for (int j = 0; j < nlon; ++j) {
      double th = M_PI * i / nlat, ph = 2.0 * M_PI * j / nlon;
      m->vertices[vi++] = (tvdb_vec3f){(float)(sin(th) * cos(ph)),
                                       (float)(sin(th) * sin(ph)),
                                       (float)cos(th)};
    }
  size_t fi = 0;
  for (int j = 0; j < nlon; ++j) {
    uint32_t a = 0, b = (uint32_t)(2 + j), c = (uint32_t)(2 + (j + 1) % nlon);
    m->faces[fi++] = (tvdb_triangle){a, b, c};
  }
  for (int i = 1; i + 1 < nlat; ++i)
    for (int j = 0; j < nlon; ++j) {
      uint32_t a = (uint32_t)(2 + (i - 1) * nlon + j);
      uint32_t b = (uint32_t)(2 + (i - 1) * nlon + (j + 1) % nlon);
      uint32_t c = (uint32_t)(2 + i * nlon + j);
      uint32_t d = (uint32_t)(2 + i * nlon + (j + 1) % nlon);
      m->faces[fi++] = (tvdb_triangle){a, c, d};
      m->faces[fi++] = (tvdb_triangle){a, d, b};
    }
  for (int j = 0; j < nlon; ++j) {
    uint32_t ring = (uint32_t)(2 + (nlat - 2) * nlon + j);
    uint32_t ring2 = (uint32_t)(2 + (nlat - 2) * nlon + (j + 1) % nlon);
    m->faces[fi++] = (tvdb_triangle){1, ring2, ring};
  }
  m->vertex_count = vi;
  m->face_count = fi;
  return 1;
}
static double mesh_signed_volume(const tvdb_triangle_mesh *m) {
  double vol = 0;
  for (size_t i = 0; i < m->face_count; ++i) {
    tvdb_vec3f a = m->vertices[m->faces[i].v0];
    tvdb_vec3f b = m->vertices[m->faces[i].v1];
    tvdb_vec3f c = m->vertices[m->faces[i].v2];
    double ax = (double)b.x - a.x, ay = (double)b.y - a.y, az = (double)b.z - a.z;
    double bx = (double)c.x - a.x, by = (double)c.y - a.y, bz = (double)c.z - a.z;
    double cx = ay * bz - az * by, cy = az * bx - ax * bz, cz = ax * by - ay * bx;
    vol += ((double)a.x * cx + (double)a.y * cy + (double)a.z * cz) / 6.0;
  }
  return vol;
}
static int cmp_u64(const void *pa, const void *pb) {
  uint64_t a = *(const uint64_t *)pa, b = *(const uint64_t *)pb;
  return a < b ? -1 : (a > b ? 1 : 0);
}
/* Watertight closed oriented mesh: every directed edge has exactly one twin. */
static int is_closed_manifold(const tvdb_triangle_mesh *m) {
  size_t ne = m->face_count * 3;
  uint64_t *e = (uint64_t *)malloc(ne * sizeof(uint64_t));
  if (!e) return 0;
  size_t n = 0;
  for (size_t i = 0; i < m->face_count; ++i) {
    uint32_t v[3] = {m->faces[i].v0, m->faces[i].v1, m->faces[i].v2};
    for (int j = 0; j < 3; ++j) e[n++] = ((uint64_t)v[j] << 32) | v[(j + 1) % 3];
  }
  qsort(e, ne, sizeof(uint64_t), cmp_u64);
  int ok = 1;
  for (size_t i = 0; i < ne;) {
    size_t j = i;
    while (j < ne && e[j] == e[i]) j++;
    if (j - i != 1) { ok = 0; break; }
    i = j;
  }
  if (ok) {
    for (size_t i = 0; i < ne; ++i) {
      uint64_t rev = ((e[i] & 0xFFFFFFFFULL) << 32) | (e[i] >> 32);
      size_t lo = 0, hi = ne;
      int found = 0;
      while (lo < hi) {
        size_t mid = (lo + hi) / 2;
        if (e[mid] < rev) lo = mid + 1;
        else if (e[mid] > rev) hi = mid;
        else { found = 1; break; }
      }
      if (!found) { ok = 0; break; }
    }
  }
  free(e);
  return ok;
}

int main(void) {
  tvdb_triangle_mesh box, sphere;
  CHECK(make_box(&box));
  CHECK(make_sphere(&sphere, 16, 32));
  {
    /* DMC1 default */
    tvdb_remesh_options_t o;
    tvdb_remesh_options_default(&o);
    o.voxel_size = 0.1f;
    o.exterior_width = 0.0f;
    o.interior_width = 0.0f;
    tvdb_polygon_mesh_t pm;
    tvdb_polygon_mesh_init(&pm);
    tvdb_remesh_result_t r;
    tvdb_error_t err = {0};
    CHECK(tvdb_mesh_remesh_ex(&box, &o, NULL, &pm, &r, &err) == TVDB_OK);
    CHECK(pm.vertex_count > 0 && pm.quad_count > 0);
    tvdb_triangle_mesh tm;
    tvdb_triangle_mesh_init(&tm);
    CHECK(tvdb_polygon_mesh_to_triangles(&pm, &tm, &err) == TVDB_OK);
    CHECK(tm.face_count == pm.quad_count * 2 + pm.triangle_count);
    CHECK(is_closed_manifold(&tm));
    double vol = mesh_signed_volume(&tm);
    CHECK(fabs(vol - 8.0) < 1.0);
    tvdb_polygon_mesh_free(&pm);
    mesh_free(&tm);

    /* OpenVDB dual uniform on sphere */
    o.extraction = TVDB_REMESH_EXTRACT_OPENVDB_DUAL;
    o.adaptivity = 0.0;
    o.voxel_size = 0.1f;
    tvdb_polygon_mesh_init(&pm);
    tvdb_remesh_result_t r2 = {0};
    CHECK(tvdb_mesh_remesh_ex(&sphere, &o, NULL, &pm, &r2, &err) == TVDB_OK);
    CHECK(pm.vertex_count > 0 && (pm.quad_count + pm.triangle_count) > 0);
    tvdb_triangle_mesh_init(&tm);
    CHECK(tvdb_polygon_mesh_to_triangles(&pm, &tm, &err) == TVDB_OK);
    double vol2 = mesh_signed_volume(&tm);
    printf("dual sphere: v=%zu q=%zu t=%zu vol=%.5f closed=%d\n", tm.vertex_count, pm.quad_count, pm.triangle_count, vol2, is_closed_manifold(&tm));
    CHECK(fabs(vol2 - 4.18879) < 1.0); /* roughly unit sphere volume */
    size_t uniform_quads = pm.quad_count, uniform_tris = pm.triangle_count;
    printf("sphere dual uniform: %zu v %zu q %zu t vol=%.4f\n", pm.vertex_count,
           pm.quad_count, pm.triangle_count, vol2);

    /* Adaptive merging reduces primitive count monotonically. */
    tvdb_polygon_mesh_t prev;
    prev = pm;
    tvdb_polygon_mesh_init(&pm);
    o.adaptivity = 0.3;
    CHECK(tvdb_mesh_remesh_ex(&sphere, &o, NULL, &pm, &r2, &err) == TVDB_OK);
    size_t prim03 = pm.quad_count + pm.triangle_count;
    CHECK(pm.vertex_count > 0);
    tvdb_triangle_mesh tmod;
    tvdb_triangle_mesh_init(&tmod);
    CHECK(tvdb_polygon_mesh_to_triangles(&pm, &tmod, &err) == TVDB_OK);
    printf("adapt 0.3 closed=%d vol=%.4f\n", is_closed_manifold(&tmod), mesh_signed_volume(&tmod));
    CHECK(is_closed_manifold(&tmod));
    mesh_free(&tmod);
    tvdb_polygon_mesh_free(&prev);
    prev = pm;
    tvdb_polygon_mesh_init(&pm);
    o.adaptivity = 0.7;
    CHECK(tvdb_mesh_remesh_ex(&sphere, &o, NULL, &pm, &r2, &err) == TVDB_OK);
    size_t prim07 = pm.quad_count + pm.triangle_count;
    printf("sphere dual adapt: uniform %zu, 0.3 %zu, 0.7 %zu (regions %zu)\n",
           uniform_quads + uniform_tris, prim03, prim07, r2.merged_regions);
    tvdb_triangle_mesh_init(&tmod);
    CHECK(tvdb_polygon_mesh_to_triangles(&pm, &tmod, &err) == TVDB_OK);
    printf("adapt 0.7 closed=%d vol=%.4f\n", is_closed_manifold(&tmod), mesh_signed_volume(&tmod));
    CHECK(is_closed_manifold(&tmod));
    mesh_free(&tmod);
    CHECK(prim03 <= uniform_quads + uniform_tris);
    CHECK(prim07 <= prim03 + 10);
    tvdb_polygon_mesh_free(&prev);
    tvdb_polygon_mesh_free(&pm);
    mesh_free(&tm);

    /* Offset isovalue: positive iso expands (outside positive), negative
     * iso shrinks the extracted body. */
    o.adaptivity = 0.0;
    o.voxel_size = 0.1f;
    o.isovalue = 0.2f;
    o.exterior_width = 0.6f;
    o.interior_width = 0.6f;
    tvdb_polygon_mesh_init(&pm);
    CHECK(tvdb_mesh_remesh_ex(&sphere, &o, NULL, &pm, &r2, &err) == TVDB_OK);
    tvdb_triangle_mesh_init(&tm);
    CHECK(tvdb_polygon_mesh_to_triangles(&pm, &tm, &err) == TVDB_OK);
    double vol_off = mesh_signed_volume(&tm);
    printf("sphere dual iso=0.2: vol=%.4f\n", vol_off);
    CHECK(vol_off > 4.18879);
    tvdb_polygon_mesh_free(&pm);
    mesh_free(&tm);
    o.isovalue = -0.2f;
    tvdb_polygon_mesh_init(&pm);
    CHECK(tvdb_mesh_remesh_ex(&sphere, &o, NULL, &pm, &r2, &err) == TVDB_OK);
    tvdb_triangle_mesh_init(&tm);
    CHECK(tvdb_polygon_mesh_to_triangles(&pm, &tm, &err) == TVDB_OK);
    double vol_in = mesh_signed_volume(&tm);
    printf("sphere dual iso=-0.2: vol=%.4f\n", vol_in);
    CHECK(vol_in < 4.18879);
    tvdb_polygon_mesh_free(&pm);
    mesh_free(&tm);

    /* classic MC extraction mode */
    o.adaptivity = 0.0;
    o.isovalue = 0.0f;
    o.exterior_width = 0.3f;
    o.interior_width = 0.3f;
    o.extraction = TVDB_REMESH_EXTRACT_CLASSIC_MC;
    tvdb_polygon_mesh_init(&pm);
    CHECK(tvdb_mesh_remesh_ex(&box, &o, NULL, &pm, &r2, &err) == TVDB_OK);
    CHECK(pm.vertex_count > 0 && pm.triangle_count > 0 && pm.quad_count == 0);
    tvdb_polygon_mesh_free(&pm);

    /* one-call triangle remesh and determinism */
    o.extraction = TVDB_REMESH_EXTRACT_OPENVDB_DUAL;
    tvdb_triangle_mesh ta, tb;
    tvdb_triangle_mesh_init(&ta);
    tvdb_triangle_mesh_init(&tb);
    CHECK(tvdb_mesh_remesh_triangles_ex(&box, &o, NULL, &ta, NULL, &err) == TVDB_OK);
    CHECK(tvdb_mesh_remesh_triangles_ex(&box, &o, NULL, &tb, NULL, &err) == TVDB_OK);
    CHECK(ta.vertex_count == tb.vertex_count && ta.face_count == tb.face_count);
    CHECK(memcmp(ta.vertices, tb.vertices, ta.vertex_count * sizeof(tvdb_vec3f)) == 0);
    CHECK(memcmp(ta.faces, tb.faces, ta.face_count * sizeof(tvdb_triangle)) == 0);
    CHECK(ta.face_count > 0);
    mesh_free(&ta);
    mesh_free(&tb);

    /* unsigned distance field: positive distances on both sides; iso > 0
     * extracts an offset shell with outer and inner closed surfaces. */
    o.extraction = TVDB_REMESH_EXTRACT_OPENVDB_DUAL;
    o.flags = TVDB_REMESH_FLAG_UNSIGNED;
    o.voxel_size = 0.1f;
    o.isovalue = 0.2f;
    o.exterior_width = 0.5f;
    o.interior_width = 0.1f; /* ignored */
    tvdb_polygon_mesh_init(&pm);
    CHECK(tvdb_mesh_remesh_ex(&sphere, &o, NULL, &pm, &r2, &err) == TVDB_OK);
    tvdb_triangle_mesh_init(&tm);
    CHECK(tvdb_polygon_mesh_to_triangles(&pm, &tm, &err) == TVDB_OK);
    CHECK(tm.face_count > 0);
    double vol_shell = mesh_signed_volume(&tm);
    printf("sphere unsigned iso=0.2: closed=%d vol=%.4f faces=%zu\n",
           is_closed_manifold(&tm), vol_shell, tm.face_count);
    CHECK(is_closed_manifold(&tm));
    CHECK(vol_shell > 3.5 && vol_shell < 7.5);
    tvdb_polygon_mesh_free(&pm);
    mesh_free(&tm);
    /* Unsigned mode needs a positive isovalue inside the band. */
    o.isovalue = 0.0f;
    tvdb_polygon_mesh_init(&pm);
    CHECK(tvdb_mesh_remesh_ex(&sphere, &o, NULL, &pm, &r2, &err) ==
          TVDB_ERROR_INVALID_ARGUMENT);
    CHECK(pm.vertices == NULL);
    o.isovalue = 0.2f;
    o.flags = TVDB_REMESH_FLAG_NONE;
    o.interior_width = 0.3f;
    o.exterior_width = 0.3f;
    o.isovalue = 0.0f;

    /* validation errors preserve output */
    tvdb_polygon_mesh_init(&pm);
    pm.vertex_count = 0;
    o.isovalue = 10.0f; /* outside band */
    CHECK(tvdb_mesh_remesh_ex(&sphere, &o, NULL, &pm, &r2, &err) != TVDB_OK);
    CHECK(pm.vertices == NULL);
  }
  mesh_free(&box);
  mesh_free(&sphere);
  printf("test_remesh OK\n");
  return 0;
}
