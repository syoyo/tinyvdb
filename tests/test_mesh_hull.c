/* Copyright (c) 2026 Syoyo Fujita and TinyVDB authors
   SPDX-License-Identifier: Apache-2.0
 *
 * Simplified hull: watertight, free of self-intersections, within budget,
 * outside the input at sampled points, on a sphere, a box and a concave
 * L-shaped block. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "tinyvdb_hull.h"

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

#define CHECK(c)                                                          \
  do {                                                                    \
    if (!(c)) {                                                           \
      fprintf(stderr, "%s:%d: CHECK failed: %s\n", __FILE__, __LINE__, #c); \
      return 1;                                                           \
    }                                                                     \
  } while (0)

static int reserve(tvdb_triangle_mesh *m, size_t nv, size_t nf) {
  m->vertices = (tvdb_vec3f *)malloc(nv * sizeof(tvdb_vec3f));
  m->faces = (tvdb_triangle *)malloc(nf * sizeof(tvdb_triangle));
  m->vertex_capacity = nv;
  m->face_capacity = nf;
  m->vertex_count = m->face_count = 0;
  return m->vertices && m->faces;
}

/* Union of axis-aligned boxes as a soup of closed boxes (overlaps allowed). */
static void add_box(tvdb_triangle_mesh *m, float x0, float y0, float z0, float x1, float y1, float z1) {
  static const uint32_t f[12][3] = {{0, 2, 1}, {0, 3, 2}, {4, 5, 6}, {4, 6, 7}, {0, 1, 5}, {0, 5, 4},
                                    {1, 2, 6}, {1, 6, 5}, {2, 3, 7}, {2, 7, 6}, {3, 0, 4}, {3, 4, 7}};
  uint32_t base = (uint32_t)m->vertex_count;
  float c[8][3] = {{x0, y0, z0}, {x1, y0, z0}, {x1, y1, z0}, {x0, y1, z0},
                   {x0, y0, z1}, {x1, y0, z1}, {x1, y1, z1}, {x0, y1, z1}};
  for (int i = 0; i < 8; ++i) m->vertices[m->vertex_count++] = (tvdb_vec3f){c[i][0], c[i][1], c[i][2]};
  for (int i = 0; i < 12; ++i)
    m->faces[m->face_count++] = (tvdb_triangle){base + f[i][0], base + f[i][1], base + f[i][2]};
}

static int make_sphere(tvdb_triangle_mesh *m, int nlat, int nlon) {
  if (!reserve(m, (size_t)(2 + (nlat - 1) * nlon), (size_t)(2 * nlon * (nlat - 1)))) return 0;
  m->vertices[m->vertex_count++] = (tvdb_vec3f){0, 0, 1};
  m->vertices[m->vertex_count++] = (tvdb_vec3f){0, 0, -1};
  for (int i = 1; i < nlat; ++i)
    for (int j = 0; j < nlon; ++j) {
      double th = M_PI * i / nlat, ph = 2 * M_PI * j / nlon;
      m->vertices[m->vertex_count++] =
          (tvdb_vec3f){(float)(sin(th) * cos(ph)), (float)(sin(th) * sin(ph)), (float)cos(th)};
    }
  for (int j = 0; j < nlon; ++j) {
    uint32_t a = 2 + j, b = 2 + (j + 1) % nlon;
    m->faces[m->face_count++] = (tvdb_triangle){0, a, b};
  }
  for (int i = 0; i + 2 < nlat; ++i)
    for (int j = 0; j < nlon; ++j) {
      uint32_t a = 2 + i * nlon + j, b = 2 + i * nlon + (j + 1) % nlon;
      uint32_t c = a + nlon, d = b + nlon;
      m->faces[m->face_count++] = (tvdb_triangle){a, c, d};
      m->faces[m->face_count++] = (tvdb_triangle){a, d, b};
    }
  uint32_t ring = 2 + (nlat - 2) * nlon;
  for (int j = 0; j < nlon; ++j)
    m->faces[m->face_count++] = (tvdb_triangle){1, ring + (j + 1) % nlon, ring + j};
  return 1;
}

static int run(const char *name, const tvdb_triangle_mesh *in, float voxel, size_t target) {
  tvdb_hull_options_t o;
  tvdb_hull_options_default(&o);
  o.voxel_size = voxel;
  o.target_faces = target;
  tvdb_triangle_mesh out;
  tvdb_triangle_mesh_init(&out);
  tvdb_hull_result_t r;
  tvdb_error_t err;
  memset(&err, 0, sizeof(err));
  tvdb_status_t st = tvdb_mesh_hull_ex(in, &o, NULL, &out, &r, &err);
  printf("%s: status %d extracted %zu faces %zu collapses %zu flips %zu moves %zu watertight %d "
         "self %zu dist [%.4f, %.4f] rej i/d/q %zu/%zu/%zu\n",
         name, (int)st, r.extracted_faces, r.faces, r.collapses, r.flips, r.moves, (int)r.watertight,
         r.self_intersections, r.min_distance, r.max_distance, r.rejected_intersection,
         r.rejected_distance, r.rejected_quality);
  CHECK(st == TVDB_OK);
  CHECK(r.watertight && tvdb_mesh_is_watertight(&out));
  CHECK(r.self_intersections == 0);
  CHECK(r.faces < r.extracted_faces);
  CHECK(r.min_distance > 0); /* sampled centroids outside the input */
  CHECK(r.max_distance < voxel + 2.0 * voxel + 1e-6); /* offset + max_error */
  tvdb_triangle_mesh_free(&out);
  return 0;
}

int main(void) {
  int fails = 0;
  tvdb_triangle_mesh s;
  tvdb_triangle_mesh_init(&s);
  if (!make_sphere(&s, 32, 64)) return 1;
  fails += run("sphere", &s, 0.05f, 400);
  tvdb_triangle_mesh_free(&s);

  tvdb_triangle_mesh b;
  tvdb_triangle_mesh_init(&b);
  if (!reserve(&b, 8, 12)) return 1;
  add_box(&b, -1, -0.5f, -0.3f, 1, 0.5f, 0.3f);
  fails += run("box", &b, 0.05f, 200);
  tvdb_triangle_mesh_free(&b);

  tvdb_triangle_mesh l;
  tvdb_triangle_mesh_init(&l);
  if (!reserve(&l, 16, 24)) return 1;
  add_box(&l, 0, 0, 0, 2, 0.5f, 0.5f); /* overlapping soup: L shape */
  add_box(&l, 0, 0, 0, 0.5f, 2, 0.5f);
  fails += run("lshape", &l, 0.05f, 300);
  tvdb_triangle_mesh_free(&l);
  return fails ? 1 : 0;
}
