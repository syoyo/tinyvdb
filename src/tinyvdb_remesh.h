/* Copyright (c) 2026 Syoyo Fujita and TinyVDB authors
   SPDX-License-Identifier: Apache-2.0 */
#pragma once

#ifdef __cplusplus
extern "C" {
#endif

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "tinyvdb_mesh.h"
#include "tinyvdb_mesh_dual.h"
#include "tinyvdb_sparse_tools.h"

/* OpenVDB-style mesh remeshing: triangle mesh -> sparse narrow-band signed
 * distance field -> dual iso-surface mesh. Uses tinyvdb's existing sparse
 * mesh-to-level-set (exact closest-face distances, winding-number signs) and
 * a port of OpenVDB's VolumeToMesh dual mesher (edge-group dual vertices,
 * quads + triangles, adaptive normal-dot region merging, optional triangle
 * relaxation). All work uses the sparse tree; no dense bounding box grid is
 * materialized. Deterministic (serial emission). */

typedef enum {
  /* Watertight sparse DMC-1 (existing tvdb_grid_volume_to_mesh_dual_one_ex):
   * shell-pinned quads, triangulated on request. Default first-slice mode. */
  TVDB_REMESH_EXTRACT_DMC1 = 0,
  /* OpenVDB-compatible dual mesher (quads and triangles; adaptive merging
   * when adaptivity > 0). */
  TVDB_REMESH_EXTRACT_OPENVDB_DUAL = 1,
  /* Sparse classic marching cubes (existing tvdb_grid_volume_to_mesh). */
  TVDB_REMESH_EXTRACT_CLASSIC_MC = 2
} tvdb_remesh_extract_t;

enum {
  TVDB_REMESH_FLAG_NONE = 0,
  /* Build an unsigned distance field (positive closest-face distances on both
   * sides within exterior_width; interior_width and sign are ignored). The
   * extracted isosurface is an offset shell at options.isovalue > 0. */
  TVDB_REMESH_FLAG_UNSIGNED = 1u << 0,
  /* tinyvdb's narrow-band distances are already exact closest-face distances,
   * so OpenVDB's bump-renormalization pass has no equivalent work here; the
   * flag is accepted for compatibility. */
  TVDB_REMESH_FLAG_DISABLE_RENORMALIZATION = 1u << 1,
  TVDB_REMESH_FLAG_DISABLE_BAND_TRIMMING = 1u << 2
};

typedef struct {
  float voxel_size;       /* > 0, world units */
  float exterior_width;   /* > isovalue (0 selects 3 * voxel_size) */
  float interior_width;   /* > 0 (0 selects 3 * voxel_size) */
  float isovalue;         /* offset surface: distance value extracted */
  double adaptivity;      /* [0,1]; OpenVDB normal-dot cell merging */
  bool relax_disoriented_triangles;
  unsigned flags;
  tvdb_level_set_sign_t sign;    /* winding-number strategy */
  size_t max_voxels;             /* 0 selects 1,000,000 */
  size_t max_cells;              /* 0 selects 1,000,000 */
  tvdb_remesh_extract_t extraction;
} tvdb_remesh_options_t;

/* Owning polygon mesh: vertices plus quads and triangles. Heap storage
 * (replaces an initialized owning output on success; failure preserves it). */
typedef struct {
  tvdb_vec3f *vertices;
  size_t vertex_count, vertex_capacity;
  tvdb_quad *quads;
  size_t quad_count, quad_capacity;
  tvdb_triangle *triangles;
  size_t triangle_count, triangle_capacity;
} tvdb_polygon_mesh_t;

typedef struct {
  size_t level_set_voxels;
  size_t vertices;
  size_t quads;
  size_t triangles;
  size_t merged_regions;
  double max_distance;
} tvdb_remesh_result_t;

void tvdb_remesh_options_default(tvdb_remesh_options_t *options);
void tvdb_polygon_mesh_init(tvdb_polygon_mesh_t *mesh);
void tvdb_polygon_mesh_free(tvdb_polygon_mesh_t *mesh);

tvdb_status_t tvdb_mesh_remesh_ex(const tvdb_triangle_mesh *mesh,
                                  const tvdb_remesh_options_t *options,
                                  tvdb_thread_pool_t *pool,
                                  tvdb_polygon_mesh_t *out,
                                  tvdb_remesh_result_t *result,
                                  tvdb_error_t *err);
bool tvdb_mesh_remesh(const tvdb_triangle_mesh *mesh,
                      const tvdb_remesh_options_t *options,
                      tvdb_polygon_mesh_t *out);

/* Deterministic conversion of a polygon mesh to a triangle mesh: quads split
 * as (v0,v1,v2), (v0,v2,v3). Output triangles follow the polygon mesh order
 * (quads first, then standalone triangles). */
tvdb_status_t tvdb_polygon_mesh_to_triangles(const tvdb_polygon_mesh_t *poly,
                                             tvdb_triangle_mesh *out,
                                             tvdb_error_t *err);

/* One-call triangle remesh: runs tvdb_mesh_remesh_ex and triangulates. */
tvdb_status_t tvdb_mesh_remesh_triangles_ex(const tvdb_triangle_mesh *mesh,
                                            const tvdb_remesh_options_t *options,
                                            tvdb_thread_pool_t *pool,
                                            tvdb_triangle_mesh *out,
                                            tvdb_remesh_result_t *result,
                                            tvdb_error_t *err);

#ifdef __cplusplus
}
#endif
