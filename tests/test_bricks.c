/* Brick trees against the sparse sampler: lookups, bounds, tiles, rays,
 * quantization, reduced resolution and the memory limit. */
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "sdf_tree_fixture.h"
#include "tinyvdb_bricks.h"
#include "tinyvdb_sparse_tools.h"
#include "tinyvdb_volume.h"

#define CHECK(x)                                            \
  do {                                                      \
    if (!(x)) {                                             \
      fprintf(stderr, "line %d: %s\n", __LINE__, #x);       \
      return 1;                                             \
    }                                                       \
  } while (0)

static unsigned int state = 1;
static float rnd(void) {
  state = state * 1664525u + 1013904223u;
  return (float)(state >> 8) / 16777216.0f;
}

/* max(0, voxel) inside the active box, else 0, interpolated in double */
static double reference(const tvdb_volume_sampler_t *s, const tvdb_grid_info_t *g, const double x[3]) {
  double sum = 0;
  int32_t base[3];
  for (int a = 0; a < 3; ++a) base[a] = (int32_t)floor(x[a]);
  for (int c = 0; c < 8; ++c) {
    double w = 1;
    int32_t at[3];
    int in = 1;
    for (int a = 0; a < 3; ++a) {
      const int u = (c >> a) & 1;
      const double f = x[a] - base[a];
      at[a] = base[a] + u;
      w *= u ? f : 1 - f;
      in = in && at[a] >= g->index_min[a] && at[a] <= g->index_max[a];
    }
    float v = 0;
    if (in) tvdb_volume_sampler_get(s, at, &v, NULL);
    if (v > 0 && isfinite(v)) sum += w * v;
  }
  return sum;
}

static int compare(const tvdb_grid_t *grid, int bits, double tolerance) {
  tvdb_error_t err = {0};
  tvdb_grid_info_t g;
  CHECK(tvdb_grid_get_info(grid, &g, &err) == TVDB_OK);
  tvdb_volume_sampler_t *s;
  CHECK(tvdb_volume_sampler_create(grid, &s, &err) == TVDB_OK);
  tvdb_bricks b;
  const tvdb_bricks_options opt = {.bits = bits, .stride = 1, .max_bytes = 0};
  CHECK(tvdb_bricks_create(grid, &opt, &b, &err) == TVDB_OK);
  const tvdb_bricks_view *v = &b.view;
  /* lookups */
  double worst = 0;
  for (int n = 0; n < 60000; ++n) {
    double x[3];
    float r[3];
    for (int a = 0; a < 3; ++a) {
      r[a] = v->box_lo[a] - 3 + rnd() * (v->box_hi[a] - v->box_lo[a] + 6);
      if (n % 3 == 0) r[a] = floorf(r[a]);
      x[a] = (double)r[a] + v->org[a];
    }
    worst = fmax(worst, fabs(tvdb_bricks_sample(v, r) - reference(s, &g, x)));
  }
  CHECK(worst <= tolerance * b.max_value);
  /* rays: the cells join up, no lookup exceeds its bound, and the integral is
   * that of a fine march with the sparse sampler */
  for (int n = 0; n < 400; ++n) {
    float o[3], d[3], t0 = 0, t1 = 1e30f, len = 0;
    for (int a = 0; a < 3; ++a) {
      const float w = v->box_hi[a] - v->box_lo[a];
      o[a] = v->box_lo[a] + (2 * rnd() - 0.5f) * w;
      d[a] = v->box_lo[a] + rnd() * w - o[a];
      if (n % 5 == a) { d[a] = 0; o[a] = floorf(v->box_lo[a] + rnd() * w); }
      len += d[a] * d[a];
    }
    if (n % 7 == 0) for (int a = 0; a < 3; ++a) o[a] = floorf(o[a]);
    len = sqrtf(len);
    if (!(len > 1e-3f) || !tvdb_bricks_clip(v, o, d, &t0, &t1)) continue;
    double sum = 0, want = 0;
    float t = t0;
    int cells = 0;
    while (t < t1) {
      tvdb_bricks_cell c;
      tvdb_bricks_step(v, o, d, t, &c);
      CHECK(c.t0 == t && c.t1 > t && ++cells < 100000);
      const float e = c.t1 < t1 ? c.t1 : t1;
      const int m = 1 + (int)((e - t) * len * 4);
      for (int k = 0; k < m; ++k) {
        const float u = t + (e - t) * ((float)k + 0.5f) / (float)m;
        const float x[3] = {o[0] + u * d[0], o[1] + u * d[1], o[2] + u * d[2]};
        const float q = tvdb_bricks_eval(v, &c, x);
        CHECK(q <= c.bound);
        if (c.bound > 0) sum += (double)q * (e - t) / m;
      }
      t = c.t1;
    }
    const int m = 1 + (int)((t1 - t0) * len * 8);
    for (int k = 0; k < m; ++k) {
      const double u = t0 + ((double)t1 - t0) * (k + 0.5) / m;
      const double x[3] = {o[0] + u * d[0] + v->org[0], o[1] + u * d[1] + v->org[1], o[2] + u * d[2] + v->org[2]};
      want += reference(s, &g, x) * ((double)t1 - t0) / m;
    }
    CHECK(fabs(sum - want) <= (0.004 + tolerance) * b.max_value * (t1 - t0));
  }
  /* the map */
  for (int r = 0; r < 3; ++r) {
    double w = b.index_to_world[r][3], z = g.index_to_world[r][3];
    for (int c = 0; c < 3; ++c) {
      w += b.index_to_world[r][c] * 5;
      z += g.index_to_world[r][c] * (5 + v->org[c]);
      double id = 0;
      for (int k = 0; k < 3; ++k) id += b.index_to_world[r][k] * b.world_to_index[k][c];
      CHECK(fabs(id - (r == c)) < 1e-9);
    }
    CHECK(fabs(w - z) < 1e-6 * (1 + fabs(z)));
  }
  printf("%d bits: %zu nodes, %zu bricks, %.2f MB, worst lookup %.2e of the maximum\n", bits, b.nodes, b.bricks, (double)b.bytes / 1048576, worst / b.max_value);
  /* the limit */
  tvdb_bricks small;
  const tvdb_bricks_options tight = {.bits = bits, .stride = 1, .max_bytes = b.bytes / 2};
  CHECK(tvdb_bricks_create(grid, &tight, &small, &err) == TVDB_ERROR_OUT_OF_MEMORY && !small.top);
  /* half the resolution keeps the integral over space */
  tvdb_bricks h;
  const tvdb_bricks_options half = {.bits = bits, .stride = 2, .max_bytes = 0};
  CHECK(tvdb_bricks_create(grid, &half, &h, &err) == TVDB_OK);
  double sum[2] = {0, 0};
  for (int k = 0; k < 2; ++k) {
    const tvdb_bricks_view *q = k ? &h.view : v;
    for (int z = 0; z <= (int)q->box_hi[2]; ++z)
      for (int y = 0; y <= (int)q->box_hi[1]; ++y)
        for (int x = 0; x <= (int)q->box_hi[0]; ++x) {
          const float p[3] = {(float)x, (float)y, (float)z};
          sum[k] += tvdb_bricks_sample(q, p) * (k ? 8 : 1);
        }
  }
  CHECK(fabs(sum[1] - sum[0]) <= (1e-4 + 4 * tolerance) * sum[0]);
  tvdb_bricks_free(&h);
  tvdb_bricks_free(&b);
  tvdb_volume_sampler_destroy(s);
  return 0;
}

/* a grid computed from two others with different extents */
static float combine(void *user, const int32_t c[3], const float *v) {
  return *(const float *)user * v[0] * v[0] + fabsf(v[1]) + 0.25f * (float)(c[0] & 3);
}
static int mapped(const tvdb_grid_t *a, const tvdb_grid_t *b2) {
  tvdb_error_t err = {0};
  float k = 0.5f;
  tvdb_volume_sampler_t *s[2];
  CHECK(tvdb_volume_sampler_create(a, &s[0], &err) == TVDB_OK && tvdb_volume_sampler_create(b2, &s[1], &err) == TVDB_OK);
  tvdb_bricks b;
  const tvdb_bricks_options opt = {.map = combine, .map_user = &k, .more = &b2, .num_more = 1};
  CHECK(tvdb_bricks_create(a, &opt, &b, &err) == TVDB_OK);
  size_t both = 0, one = 0;
  for (int z = -2; z <= (int)b.view.box_hi[2] + 2; ++z)
    for (int y = -2; y <= (int)b.view.box_hi[1] + 2; ++y)
      for (int x = -2; x <= (int)b.view.box_hi[0] + 2; ++x) {
        const float p[3] = {(float)x, (float)y, (float)z};
        const int32_t c[3] = {x + b.view.org[0], y + b.view.org[1], z + b.view.org[2]};
        float v[2] = {0, 0};
        int on[2] = {0, 0};
        for (int g = 0; g < 2; ++g) tvdb_volume_sampler_get(s[g], c, &v[g], &on[g]);
        const float want = on[0] || on[1] ? combine(&k, c, v) : 0.0f;
        CHECK(fabsf(tvdb_bricks_sample(&b.view, p) - want) <= 1e-6f * (1 + want));
        both += on[0] && on[1];
        one += on[0] != on[1];
      }
  CHECK(both && one);
  tvdb_bricks_free(&b);
  tvdb_volume_sampler_destroy(s[0]);
  tvdb_volume_sampler_destroy(s[1]);
  const tvdb_bricks_options none = {.more = &b2, .num_more = 1};
  CHECK(tvdb_bricks_create(a, &none, &b, &err) == TVDB_ERROR_INVALID_ARGUMENT);
  return 0;
}

int main(int argc, char **argv) {
  tvdb_error_t err = {0};
  /* a solid sphere (tiles inside, negative values as 0) and a grid from a file */
  tvdb_grid_t grid;
  CHECK(sdf_fixture_cube(&grid, 40, 1, 0));
  for (int bits = 8; bits <= 32; bits *= 2)
    if (compare(&grid, bits, bits == 32 ? 2e-6 : bits == 16 ? 2e-5 : 4e-3)) return 1;
  tvdb_grid_t small, other;
  CHECK(sdf_fixture_cube(&small, 24, 1, 0) && sdf_fixture_cube(&other, 24, 1, 0));
  for (int a = 0; a < 3; ++a) other.transform.scale_values[a] *= 2, other.transform.voxel_size[a] *= 2;
  if (mapped(&grid, &small) || mapped(&small, &grid)) return 1;
  tvdb_bricks no;
  const tvdb_grid_t *more = &other;
  float k = 1;
  const tvdb_bricks_options differ = {.map = combine, .map_user = &k, .more = &more, .num_more = 1};
  CHECK(tvdb_bricks_create(&grid, &differ, &no, &err) == TVDB_ERROR_UNSUPPORTED_TRANSFORM);
  tvdb_grid_destroy_owned(&small);
  tvdb_grid_destroy_owned(&other);
  tvdb_grid_destroy_owned(&grid);
  if (argc > 1) {
    tvdb_file_t f = {0};
    CHECK(tvdb_file_open(&f, argv[1], NULL, &err) == TVDB_OK);
    CHECK(tvdb_read_grid(&f, 0, &err) == TVDB_OK);
    for (int bits = 8; bits <= 32; bits *= 2)
      if (compare(&f.grids[0], bits, bits == 32 ? 2e-6 : bits == 16 ? 2e-5 : 4e-3)) return 1;
    tvdb_file_close(&f);
  }
  tvdb_bricks b;
  CHECK(tvdb_bricks_create(NULL, NULL, &b, &err) == TVDB_ERROR_INVALID_ARGUMENT);
  puts("test_bricks passed");
  return 0;
}
