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
#include "tinyvdb_remesh.h"

/* Simplified hull mesh from a sparse signed distance field.
 *
 *   1. Sparse narrow-band level set of the input (exact closest-face
 *      distances, winding-number signs; soups and open meshes work).
 *   2. Watertight sparse DMC-1 extraction at isovalue `offset` (>= 0), so the
 *      extracted surface lies `offset` outside the input.
 *   3. Quadric edge-collapse simplification to `target_faces`. Every collapse
 *      keeps the mesh a closed 2-manifold (link condition), never flips or
 *      degenerates a face, keeps triangle quality above `min_quality` (or the
 *      replaced faces' own quality), keeps sampled points of the changed faces
 *      within `offset + max_error` of the input, and rejects any new face that
 *      intersects another face (uniform hash grid, triangle tests in double).
 *      With `enclose`, a changed face must not touch any input triangle and
 *      a moved vertex must be outside (winding number) by `min_clearance`,
 *      so the hull stays outside the input up to floating-point rounding.
 *   4. Tidy: quality-improving edge flips and tangential smoothing that keeps
 *      each vertex's distance to the input, under the same checks.
 *
 * The extraction itself is not checked for enclosure; the comparison harness
 * verifies the final hull with an exact external checker. Watertightness
 * and freedom from self-intersections are re-checked on the final mesh and
 * reported in tvdb_hull_result_t.
 *
 * Deterministic: serial, fixed tie-breaks; the pool is used only by the level
 * set and extraction (which are themselves deterministic). */

typedef enum {
  /* Signed when every input edge is shared by two opposite faces (closed
   * shells, intersecting closed shells allowed), unsigned otherwise. */
  TVDB_HULL_SIGN_AUTO = 0,
  /* Winding-number signed distance: the offset surface of the solid. */
  TVDB_HULL_SIGN_WINDING = 1,
  /* Unsigned distance: an offset shell that wraps open sheets from both
   * sides. Shells nested inside another shell (inside closed parts) are
   * dropped, so the hull is the outer wrap. */
  TVDB_HULL_SIGN_UNSIGNED = 2
} tvdb_hull_sign_t;

typedef struct {
  float voxel_size;      /* > 0, world units */
  float offset;          /* extraction isovalue >= 0; 0 selects 1 voxel */
  size_t target_faces;   /* 0 keeps the extracted mesh (tidy only) */
  double max_error;      /* allowed distance above offset; 0 selects 2 * voxel */
  double min_clearance;  /* lowest distance of a moved vertex when enclose; 0 selects 0.25 * offset */
  double min_quality;    /* triangle quality floor in (0,1]; 0 selects 0.1 */
  unsigned tidy_rounds;  /* 0 selects 4 */
  bool enclose;          /* keep the hull outside the input */
  tvdb_hull_sign_t sign;  /* distance sign; AUTO by default */
  bool no_tidy;          /* skip the tidy pass */
  size_t max_voxels;     /* level-set budget; 0 selects 1,000,000 */
  size_t max_cells;      /* extraction budget; 0 selects 1,000,000 */
} tvdb_hull_options_t;

typedef struct {
  size_t level_set_voxels;
  size_t extracted_faces;
  bool unsigned_distance;      /* the unsigned mode ran */
  size_t dropped_shells;       /* nested shells removed (unsigned mode) */
  size_t split_vertices;       /* vertex copies that separate non-manifold sheets */
  unsigned extraction_retries; /* re-extractions at a 2% larger isovalue (non-manifold edges) */
  size_t faces;
  size_t collapses;
  size_t rejected_intersection;
  size_t rejected_distance;
  size_t rejected_quality;
  size_t flips;
  size_t moves;
  bool watertight;           /* every edge shared by exactly two opposite faces */
  size_t self_intersections; /* intersecting non-adjacent face pairs */
  double max_distance;       /* largest sampled distance to the input */
  double min_distance;       /* smallest sampled signed distance (negative: inside) */
} tvdb_hull_result_t;

void tvdb_hull_options_default(tvdb_hull_options_t *options);

/* `out` must be an initialized owning mesh; success replaces it. Failure
 * preserves it. `result` may be NULL. */
tvdb_status_t tvdb_mesh_hull_ex(const tvdb_triangle_mesh *mesh,
                                const tvdb_hull_options_t *options,
                                tvdb_thread_pool_t *pool,
                                tvdb_triangle_mesh *out,
                                tvdb_hull_result_t *result,
                                tvdb_error_t *err);

/* Mesh checks used by the hull pipeline, exposed for tests and tools. */
bool tvdb_mesh_is_watertight(const tvdb_triangle_mesh *mesh);
size_t tvdb_mesh_count_self_intersections(const tvdb_triangle_mesh *mesh);

#ifdef __cplusplus
}
#endif
