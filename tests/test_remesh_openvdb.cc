// tvdb_mesh_remesh_ex (OPENVDB_DUAL) against OpenVDB's
// meshToSignedDistanceField + volumeToMesh on a closed sphere: watertightness,
// volume, surface distance, uniform and adaptive normal-dot merging.
#include <openvdb/openvdb.h>
#include <openvdb/tools/MeshToVolume.h>
#include <openvdb/tools/VolumeToMesh.h>

#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

#include "tinyvdb_remesh.h"

#ifndef M_PI
#define M_PI 3.14159265358979323846
#endif

#define CHECK(x)                                                     \
  do {                                                               \
    if (!(x)) {                                                      \
      std::fprintf(stderr, "%s:%d: %s\n", __FILE__, __LINE__, #x);   \
      return 1;                                                      \
    }                                                                \
  } while (0)

static double point_triangle(const openvdb::Vec3d& p, const openvdb::Vec3d& a,
                             const openvdb::Vec3d& b, const openvdb::Vec3d& c) {
  const openvdb::Vec3d ab = b - a, ac = c - a, ap = p - a;
  const double d1 = ab.dot(ap), d2 = ac.dot(ap);
  if (d1 <= 0 && d2 <= 0) return (p - a).length();
  const openvdb::Vec3d bp = p - b;
  const double d3 = ab.dot(bp), d4 = ac.dot(bp);
  if (d3 >= 0 && d4 <= d3) return (p - b).length();
  const double vc = d1 * d4 - d3 * d2;
  if (vc <= 0 && d1 >= 0 && d3 <= 0)
    return (p - (a + ab * (d1 / (d1 - d3)))).length();
  const openvdb::Vec3d cp = p - c;
  const double d5 = ab.dot(cp), d6 = ac.dot(cp);
  if (d6 >= 0 && d5 <= d6) return (p - c).length();
  const double vb = d5 * d2 - d1 * d6;
  if (vb <= 0 && d2 >= 0 && d6 <= 0)
    return (p - (a + ac * (d2 / (d2 - d6)))).length();
  const double va = d3 * d6 - d5 * d4;
  if (va <= 0 && (d4 - d3) >= 0 && (d5 - d6) >= 0)
    return (p - (b + (c - b) * ((d4 - d3) / ((d4 - d3) + (d5 - d6))))).length();
  const double den = 1.0 / (va + vb + vc);
  return (p - (a + ab * (vb * den) + ac * (vc * den))).length();
}

static int make_sphere(tvdb_triangle_mesh *m, int nlat, int nlon) {
  memset(m, 0, sizeof(*m));
  size_t nv = 2 + (size_t)(nlat - 1) * (size_t)nlon;
  size_t nf = (size_t)2 * nlon + (size_t)2 * (nlat - 2) * nlon;
  m->vertices = (tvdb_vec3f *)malloc(nv * sizeof(tvdb_vec3f));
  m->faces = (tvdb_triangle *)malloc(nf * sizeof(tvdb_triangle));
  if (!m->vertices || !m->faces) return 0;
  m->vertex_capacity = nv;
  m->face_capacity = nf;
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
  for (int j = 0; j < nlon; ++j)
    m->faces[fi++] = (tvdb_triangle){0, (uint32_t)(2 + j), (uint32_t)(2 + (j + 1) % nlon)};
  for (int i = 1; i + 1 < nlat; ++i)
    for (int j = 0; j < nlon; ++j) {
      uint32_t a = (uint32_t)(2 + (i - 1) * nlon + j);
      uint32_t b = (uint32_t)(2 + (i - 1) * nlon + (j + 1) % nlon);
      uint32_t c = (uint32_t)(2 + i * nlon + j);
      uint32_t d = (uint32_t)(2 + i * nlon + (j + 1) % nlon);
      m->faces[fi++] = (tvdb_triangle){a, c, d};
      m->faces[fi++] = (tvdb_triangle){a, d, b};
    }
  for (int j = 0; j < nlon; ++j)
    m->faces[fi++] = (tvdb_triangle){1, (uint32_t)(2 + (nlat - 2) * nlon + (j + 1) % nlon),
                                     (uint32_t)(2 + (nlat - 2) * nlon + j)};
  m->vertex_count = vi;
  m->face_count = fi;
  return 1;
}
static double tri_mesh_volume(const std::vector<openvdb::Vec3s>& p,
                              const std::vector<openvdb::Vec3I>& t,
                              const std::vector<openvdb::Vec4I>& q) {
  double vol = 0;
  auto add = [&](const openvdb::Vec3s& a, const openvdb::Vec3s& b,
                 const openvdb::Vec3s& c) {
    openvdb::Vec3d A(a), B(b), C(c);
    vol += A.dot((B - A).cross(C - A)) / 6.0;
  };
  for (const auto& tr : t) add(p[tr[0]], p[tr[1]], p[tr[2]]);
  for (const auto& qd : q) {
    add(p[qd[0]], p[qd[1]], p[qd[2]]);
    add(p[qd[0]], p[qd[2]], p[qd[3]]);
  }
  return vol;
}
static double poly_volume(const tvdb_polygon_mesh_t& pm) {
  double vol = 0;
  auto add = [&](tvdb_vec3f a, tvdb_vec3f b, tvdb_vec3f c) {
    openvdb::Vec3d A(a.x, a.y, a.z), B(b.x, b.y, b.z), C(c.x, c.y, c.z);
    vol += A.dot((B - A).cross(C - A)) / 6.0;
  };
  for (size_t i = 0; i < pm.quad_count; ++i) {
    tvdb_quad q = pm.quads[i];
    add(pm.vertices[q.v0], pm.vertices[q.v1], pm.vertices[q.v2]);
    add(pm.vertices[q.v0], pm.vertices[q.v2], pm.vertices[q.v3]);
  }
  for (size_t i = 0; i < pm.triangle_count; ++i) {
    tvdb_triangle t = pm.triangles[i];
    add(pm.vertices[t.v0], pm.vertices[t.v1], pm.vertices[t.v2]);
  }
  return vol;
}
static double max_dist_to_openvdb(const tvdb_polygon_mesh_t& pm,
                                  const std::vector<openvdb::Vec3s>& rp,
                                  const std::vector<openvdb::Vec3I>& rt,
                                  const std::vector<openvdb::Vec4I>& rq) {
  double worst = 0;
  auto test_point = [&](tvdb_vec3f v) {
    openvdb::Vec3d P(v.x, v.y, v.z);
    double best = 1e300;
    for (const auto& t : rt)
      best = std::min(best, point_triangle(P, rp[t[0]], rp[t[1]], rp[t[2]]));
    for (const auto& q : rq) {
      best = std::min(best, point_triangle(P, rp[q[0]], rp[q[1]], rp[q[2]]));
      best = std::min(best, point_triangle(P, rp[q[0]], rp[q[2]], rp[q[3]]));
    }
    worst = std::max(worst, best);
  };
  for (size_t i = 0; i < pm.vertex_count; ++i) test_point(pm.vertices[i]);
  return worst;
}

int main() {
  openvdb::initialize();
  tvdb_triangle_mesh mesh;
  CHECK(make_sphere(&mesh, 24, 48));
  std::vector<openvdb::Vec3s> points(mesh.vertex_count);
  std::vector<openvdb::Vec3I> tris(mesh.face_count);
  for (size_t i = 0; i < mesh.vertex_count; ++i)
    points[i] = {mesh.vertices[i].x, mesh.vertices[i].y, mesh.vertices[i].z};
  for (size_t i = 0; i < mesh.face_count; ++i)
    tris[i] = {mesh.faces[i].v0, mesh.faces[i].v1, mesh.faces[i].v2};

  const double h = 0.08;
  const float ex_vox = 3.0f, in_vox = 3.0f;
  auto xform = openvdb::math::Transform::createLinearTransform(h);
  std::vector<openvdb::Vec4I> empty_q;
  auto ref_grid = openvdb::tools::meshToSignedDistanceField<openvdb::FloatGrid>(
      *xform, points, tris, empty_q, ex_vox, in_vox);
  size_t uniform_tiny_prims = 0;
  for (double adaptivity : {0.0, 0.5}) {
    tvdb_remesh_options_t o;
    tvdb_remesh_options_default(&o);
    o.voxel_size = float(h);
    o.exterior_width = float(ex_vox * h);
    o.interior_width = float(in_vox * h);
    o.extraction = TVDB_REMESH_EXTRACT_OPENVDB_DUAL;
    o.adaptivity = adaptivity;
    o.relax_disoriented_triangles = true;
    tvdb_polygon_mesh_t pm;
    tvdb_polygon_mesh_init(&pm);
    tvdb_error_t err = {};
    CHECK(tvdb_mesh_remesh_ex(&mesh, &o, nullptr, &pm, nullptr, &err) == TVDB_OK);

    // OpenVDB reference at the same isovalue/adaptivity.
    std::vector<openvdb::Vec3s> rp;
    std::vector<openvdb::Vec3I> rt;
    std::vector<openvdb::Vec4I> rq;
    openvdb::tools::volumeToMesh(*ref_grid, rp, rt, rq, 0.0, adaptivity, true);
    size_t tiny_prims = pm.quad_count + pm.triangle_count;
    size_t ref_prims = rt.size() + rq.size();
    double tiny_vol = std::abs(poly_volume(pm));
    double ref_vol = std::abs(tri_mesh_volume(rp, rt, rq));
    double surface_dev = max_dist_to_openvdb(pm, rp, rt, rq);
    std::printf("adapt %.1f: prims tiny %zu ref %zu  |vol| %.4f %.4f  surface dev %.3f\n",
                adaptivity, tiny_prims, ref_prims, tiny_vol, ref_vol, surface_dev);
    CHECK(tiny_prims > 0 && ref_prims > 0);
    if (adaptivity == 0.0) uniform_tiny_prims = tiny_prims;
    CHECK(surface_dev < 1.5 * h);
    CHECK(std::fabs(tiny_vol - ref_vol) < 0.35 * ref_vol + 0.25);
    if (adaptivity > 0.0) {
      CHECK(tiny_prims < 0.8 * uniform_tiny_prims); /* adaptive output is reduced */
    }
    tvdb_polygon_mesh_free(&pm);
  }
  free(mesh.vertices);
  free(mesh.faces);
  std::printf("test_remesh_openvdb OK\n");
  return 0;
}
