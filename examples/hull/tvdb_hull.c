/* Copyright (c) 2026 Syoyo Fujita and TinyVDB authors
   SPDX-License-Identifier: Apache-2.0
 *
 * tvdb_hull: simplified watertight hull of an OBJ mesh.
 *
 *   tvdb_hull --check mesh.obj   (watertight and self-intersection count)
 *   tvdb_hull in.obj out.obj [--voxel V | --resolution N] [--faces N]
 *             [--offset D] [--max-error E] [--min-quality Q] [--no-enclose]
 *             [--no-tidy] [--signed|--unsigned] [--max-voxels N] [--max-cells N]
 *
 * Prints a JSON report on stdout. --resolution N picks voxel = longest bbox
 * side / N (default 128).
 */
#define _POSIX_C_SOURCE 199309L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifdef _WIN32
#ifndef WIN32_LEAN_AND_MEAN
#define WIN32_LEAN_AND_MEAN
#endif
#ifndef NOMINMAX
#define NOMINMAX
#endif
#include <windows.h>
#else
#include <time.h>
#endif

#include "tinyvdb_hull.h"

/* Seconds of a monotonic clock. MSVC has no clock_gettime. */
static double now_seconds(void) {
#ifdef _WIN32
  LARGE_INTEGER f, c;
  QueryPerformanceFrequency(&f);
  QueryPerformanceCounter(&c);
  return (double)c.QuadPart / (double)f.QuadPart;
#else
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return (double)t.tv_sec + 1e-9 * (double)t.tv_nsec;
#endif
}

static int push_vertex(tvdb_triangle_mesh *m, float x, float y, float z) {
  if (m->vertex_count == m->vertex_capacity) {
    size_t cap = m->vertex_capacity ? 2 * m->vertex_capacity : 1024;
    tvdb_vec3f *v = (tvdb_vec3f *)realloc(m->vertices, cap * sizeof(tvdb_vec3f));
    if (!v) return 0;
    m->vertices = v;
    m->vertex_capacity = cap;
  }
  m->vertices[m->vertex_count++] = (tvdb_vec3f){x, y, z};
  return 1;
}

static int push_face(tvdb_triangle_mesh *m, uint32_t a, uint32_t b, uint32_t c) {
  if (m->face_count == m->face_capacity) {
    size_t cap = m->face_capacity ? 2 * m->face_capacity : 1024;
    tvdb_triangle *f = (tvdb_triangle *)realloc(m->faces, cap * sizeof(tvdb_triangle));
    if (!f) return 0;
    m->faces = f;
    m->face_capacity = cap;
  }
  m->faces[m->face_count++] = (tvdb_triangle){a, b, c};
  return 1;
}

/* Minimal OBJ reader: v and f records (polygons fan-triangulated; v/vt/vn
 * and negative indices accepted). */
static int load_obj(const char *path, tvdb_triangle_mesh *m) {
  FILE *fp = fopen(path, "r");
  if (!fp) return 0;
  char line[4096];
  int ok = 1;
  while (ok && fgets(line, sizeof(line), fp)) {
    if (line[0] == 'v' && line[1] == ' ') {
      float x, y, z;
      if (sscanf(line + 2, "%f %f %f", &x, &y, &z) == 3) ok = push_vertex(m, x, y, z);
    } else if (line[0] == 'f' && line[1] == ' ') {
      long idx[64];
      int n = 0;
      char *s = line + 2;
      while (*s && n < 64) {
        while (*s == ' ' || *s == '\t') ++s;
        if (!*s || *s == '\n' || *s == '\r') break;
        char *end;
        long v = strtol(s, &end, 10);
        if (end == s) break;
        idx[n++] = v < 0 ? (long)m->vertex_count + v : v - 1;
        s = end;
        while (*s && *s != ' ' && *s != '\t') ++s;
      }
      for (int i = 1; ok && i + 1 < n; ++i)
        ok = push_face(m, (uint32_t)idx[0], (uint32_t)idx[i], (uint32_t)idx[i + 1]);
    }
  }
  fclose(fp);
  for (size_t i = 0; ok && i < m->face_count; ++i)
    ok = m->faces[i].v0 < m->vertex_count && m->faces[i].v1 < m->vertex_count && m->faces[i].v2 < m->vertex_count;
  return ok && m->face_count;
}

static int save_obj(const char *path, const tvdb_triangle_mesh *m) {
  FILE *fp = fopen(path, "w");
  if (!fp) return 0;
  for (size_t i = 0; i < m->vertex_count; ++i)
    fprintf(fp, "v %.9g %.9g %.9g\n", m->vertices[i].x, m->vertices[i].y, m->vertices[i].z);
  for (size_t i = 0; i < m->face_count; ++i)
    fprintf(fp, "f %u %u %u\n", m->faces[i].v0 + 1, m->faces[i].v1 + 1, m->faces[i].v2 + 1);
  return fclose(fp) == 0;
}

int main(int argc, char **argv) {
  if (argc == 3 && !strcmp(argv[1], "--check")) {
    tvdb_triangle_mesh m;
    tvdb_triangle_mesh_init(&m);
    if (!load_obj(argv[2], &m)) {
      fprintf(stderr, "cannot read %s\n", argv[2]);
      return 1;
    }
    printf("{\"faces\":%zu,\"watertight\":%s,\"self_intersections\":%zu}\n", m.face_count,
           tvdb_mesh_is_watertight(&m) ? "true" : "false", tvdb_mesh_count_self_intersections(&m));
    tvdb_triangle_mesh_free(&m);
    return 0;
  }
  if (argc < 3) {
    fprintf(stderr, "usage: tvdb_hull in.obj out.obj [--voxel V | --resolution N] [--faces N] "
                    "[--offset D] [--max-error E] [--min-quality Q] [--no-enclose] [--no-tidy] [--signed|--unsigned] "
                    "[--max-voxels N] [--max-cells N]\n");
    return 2;
  }
  tvdb_hull_options_t o;
  tvdb_hull_options_default(&o);
  double voxel = 0, resolution = 128;
  o.target_faces = 2000;
  o.max_voxels = 20000000;
  o.max_cells = 20000000;
  for (int i = 3; i < argc; ++i) {
    const char *a = argv[i];
    const char *v = i + 1 < argc ? argv[i + 1] : NULL;
    if (!strcmp(a, "--no-enclose")) o.enclose = false;
    else if (!strcmp(a, "--no-tidy")) o.no_tidy = true;
    else if (!strcmp(a, "--signed")) o.sign = TVDB_HULL_SIGN_WINDING;
    else if (!strcmp(a, "--unsigned")) o.sign = TVDB_HULL_SIGN_UNSIGNED;
    else if (v && !strcmp(a, "--voxel")) { voxel = atof(v); ++i; }
    else if (v && !strcmp(a, "--resolution")) { resolution = atof(v); ++i; }
    else if (v && !strcmp(a, "--faces")) { o.target_faces = (size_t)atoll(v); ++i; }
    else if (v && !strcmp(a, "--offset")) { o.offset = (float)atof(v); ++i; }
    else if (v && !strcmp(a, "--max-error")) { o.max_error = atof(v); ++i; }
    else if (v && !strcmp(a, "--min-quality")) { o.min_quality = atof(v); ++i; }
    else if (v && !strcmp(a, "--max-voxels")) { o.max_voxels = (size_t)atoll(v); ++i; }
    else if (v && !strcmp(a, "--max-cells")) { o.max_cells = (size_t)atoll(v); ++i; }
    else {
      fprintf(stderr, "unknown or incomplete option: %s\n", a);
      return 2;
    }
  }
  tvdb_triangle_mesh in;
  tvdb_triangle_mesh_init(&in);
  if (!load_obj(argv[1], &in)) {
    fprintf(stderr, "cannot read %s\n", argv[1]);
    return 1;
  }
  if (!(voxel > 0)) {
    float lo[3] = {1e30f, 1e30f, 1e30f}, hi[3] = {-1e30f, -1e30f, -1e30f};
    for (size_t i = 0; i < in.vertex_count; ++i) {
      float c[3] = {in.vertices[i].x, in.vertices[i].y, in.vertices[i].z};
      for (int k = 0; k < 3; ++k) {
        if (c[k] < lo[k]) lo[k] = c[k];
        if (c[k] > hi[k]) hi[k] = c[k];
      }
    }
    double ext = 0;
    for (int k = 0; k < 3; ++k)
      if (hi[k] - lo[k] > ext) ext = hi[k] - lo[k];
    voxel = ext / resolution;
  }
  o.voxel_size = (float)voxel;
  tvdb_triangle_mesh out;
  tvdb_triangle_mesh_init(&out);
  tvdb_hull_result_t r;
  tvdb_error_t err;
  memset(&err, 0, sizeof(err));
  double t0 = now_seconds();
  tvdb_status_t st = tvdb_mesh_hull_ex(&in, &o, NULL, &out, &r, &err);
  double secs = now_seconds() - t0;
  if (st != TVDB_OK) {
    printf("{\"status\":%d,\"error\":\"%s\"}\n", (int)st, err.message);
    return 1;
  }
  if (!save_obj(argv[2], &out)) {
    fprintf(stderr, "cannot write %s\n", argv[2]);
    return 1;
  }
  printf("{\"status\":0,\"input_faces\":%zu,\"voxel\":%.9g,\"level_set_voxels\":%zu,"
         "\"unsigned\":%s,\"dropped_shells\":%zu,\"extraction_retries\":%u,\"split_vertices\":%zu,\"extracted_faces\":%zu,\"faces\":%zu,\"collapses\":%zu,\"flips\":%zu,\"moves\":%zu,"
         "\"rejected_intersection\":%zu,\"rejected_distance\":%zu,\"rejected_quality\":%zu,"
         "\"watertight\":%s,\"self_intersections\":%zu,\"min_distance\":%.9g,\"max_distance\":%.9g,"
         "\"seconds\":%.3f}\n",
         in.face_count, voxel, r.level_set_voxels, r.unsigned_distance ? "true" : "false", r.dropped_shells,
         r.extraction_retries, r.split_vertices, r.extracted_faces, r.faces, r.collapses, r.flips,
         r.moves, r.rejected_intersection, r.rejected_distance, r.rejected_quality,
         r.watertight ? "true" : "false", r.self_intersections, r.min_distance, r.max_distance, secs);
  tvdb_triangle_mesh_free(&in);
  tvdb_triangle_mesh_free(&out);
  return 0;
}
