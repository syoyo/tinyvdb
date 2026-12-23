cmake_minimum_required(VERSION 3.5...3.28)

project(tinyvdb VERSION 0.9.1 LANGUAGES C CXX)

# options
option(TINYVDB_USE_CCACHE "Use ccache for faster recompile." ON)
option(TINYVDB_BUILD_TESTS "Build tests" OFF)
option(TINYVDB_BUILD_BENCH "Build the CPU and optional GPU performance harnesses" OFF)
option(TINYVDB_BUILD_EXAMPLES "Build examples" ON)
option(TINYVDB_USE_SYSTEM_ZLIB "Use system zlib instead of bundled miniz" OFF)
option(TINYVDB_USE_ZSTD "Enable ZSTD compression support in BLOSC frames" ON)
option(TINYVDB_USE_SYSTEM_ZSTD "Use system zstd instead of bundled deps/zstd" OFF)
option(TINYVDB_USE_SYSTEM_BLOSC "Link system libblosc for real BLOSC framing in NanoVDB I/O" OFF)
option(TINYVDB_BUILD_VDBRENDER "Build vdbrender volume path tracer example" ON)
option(TINYVDB_BUILD_TVDBVIEW "Build tvdbview OpenGL VDB viewer example" ON)
option(TINYVDB_BUILD_OPENVDB_TESTS "Build optional maintenance tests against installed OpenVDB" OFF)
option(TINYVDB_BUILD_PYTHON "Build Python extension" OFF)
option(TINYVDB_OPENMP "Enable OpenMP parallelism in mesh/ops kernels" OFF)
set(TINYVDB_THREAD_BACKEND "AUTO" CACHE STRING "Task backend: AUTO, C11, GCD, PTHREAD, NONE")
set_property(CACHE TINYVDB_THREAD_BACKEND PROPERTY STRINGS AUTO C11 GCD PTHREAD NONE)
option(TINYVDB_SIMD "Enable SSE2/AVX2/F16C SIMD paths (x86-64 only; scalar fallback otherwise)" ON)
option(TINYVDB_BUILD_GPU "Build optional runtime-loaded GPU backend (Vulkan first, CUDA via Driver API + NVRTC)" ON)
option(TINYVDB_BUILD_LEAN_DIFF "Run the Lean differential checks against vdbdump (opt-in; needs the Lean toolchain)" OFF)

# cmake modules
list(APPEND CMAKE_MODULE_PATH ${PROJECT_SOURCE_DIR}/cmake)
list(APPEND CMAKE_MODULE_PATH ${PROJECT_SOURCE_DIR}/cmake/sanitizers)
find_package(Sanitizers QUIET)

# C's math functions need libm on Unix-like systems. On Windows they are part
# of the C runtime, so use an empty interface target there.
add_library(tinyvdb_math INTERFACE)
if(NOT WIN32)
  target_link_libraries(tinyvdb_math INTERFACE m)
endif()

# C11 for the library, C++11 for examples
set(CMAKE_C_STANDARD 11)
set(CMAKE_C_STANDARD_REQUIRED ON)
set(CMAKE_C_EXTENSIONS OFF)
# MSVC gates <stdatomic.h> behind an opt-in flag (VS 2022 17.5+).
if(MSVC)
  add_compile_options($<$<COMPILE_LANGUAGE:C>:/experimental:c11atomics>)
endif()

set(CMAKE_CXX_STANDARD 11)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)

# Floating-point contraction (fusing a*b+c into one FMA, which rounds once).
# GCC's default depends on the language mode: with strict -std=c11/-std=c++11
# (extensions are off, above) it is "off", so GCC never fuses on its own.
# Clang's default is "on" whatever -std says, and the SIMD sources are built
# with -mfma, so clang would fuse the scalar arithmetic in those files but not
# in files built without -mfma. Identical expressions then round differently
# from file to file; e.g. the merged-grid size computed by tvdb_merge_grids
# (SIMD library) and tvdb_gpu_merge_grids (GPU library) differed by one voxel
# under clang. Pin clang to GCC's effective behaviour so results do not depend
# on the compiler or on which file an expression lives in. Explicit FMA
# intrinsics in the SIMD kernels are unaffected.
if(CMAKE_C_COMPILER_ID MATCHES "Clang")
  if(CMAKE_C_COMPILER_FRONTEND_VARIANT STREQUAL "MSVC")
    # clang-cl takes clang's own options behind /clang:.
    add_compile_options("$<$<COMPILE_LANGUAGE:C,CXX>:/clang:-ffp-contract=off>")
  else()
    add_compile_options("$<$<COMPILE_LANGUAGE:C,CXX>:-ffp-contract=off>")
  endif()
endif()

# The library in src/ is C11 and must stay that way: no C++ translation units,
# no exceptions, no RTTI. Everything outside the library (examples, Python and
# WebAssembly bindings) is C++ only because its host API demands it -- the
# Python C API and Emscripten's embind are C++ interfaces.
#
# Disable exceptions and RTTI for all C++ so that stays a property of the build
# rather than a convention. The binding layers report failure through
# TinyVDB.lastError() instead of throwing, so nothing needs to catch. Turn
# TVDB_ALLOW_CXX_EXCEPTIONS on only if some future host API forces it back.
option(TVDB_ALLOW_CXX_EXCEPTIONS
       "Allow C++ exceptions in binding/example code (off by default)")
if(NOT TVDB_ALLOW_CXX_EXCEPTIONS)
  if(MSVC)
    string(APPEND CMAKE_CXX_FLAGS " /EHs-c- /GR-")
  else()
    string(APPEND CMAKE_CXX_FLAGS " -fno-exceptions -fno-rtti")
  endif()
endif()

# Resolve an interpreter and its stable-ABI development files together, so
# CTest cannot select a newer interpreter whose headers are unavailable.
if(TINYVDB_BUILD_PYTHON)
  cmake_minimum_required(VERSION 3.26)
  find_package(Python3 3.11 REQUIRED COMPONENTS Interpreter Development.SABIModule)
endif()

# [ccache]
if(TINYVDB_USE_CCACHE)
  if(NOT MSVC)
    find_program(CCACHE_EXE ccache)
    if(CCACHE_EXE)
      message(STATUS "Using ccache: ${CCACHE_EXE}")
      set(CMAKE_C_COMPILER_LAUNCHER "${CCACHE_EXE}")
      set(CMAKE_CXX_COMPILER_LAUNCHER "${CCACHE_EXE}")
    endif()
  endif()
endif()

# tinyvdb static library (C11 implementation + miniz + lz4)
set(TINYVDB_C_SOURCES
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_io.c
  ${PROJECT_SOURCE_DIR}/src/lz4.c)
if(NOT TINYVDB_USE_SYSTEM_ZLIB)
  list(APPEND TINYVDB_C_SOURCES ${PROJECT_SOURCE_DIR}/src/miniz.c)
endif()

add_library(tinyvdb STATIC ${TINYVDB_C_SOURCES})

# Mesh/ops C helper library
add_library(tinyvdb_mesh_ops STATIC
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_mesh.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_mesh_dual.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_ops.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_poisson.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_sample.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_tsdf.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_topology.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_ray.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_sparse.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_sparse_tree.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_tree.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_sparse_tools.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_autograd.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_levelset.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_thread.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_sdf_tree.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_stats.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_grid_index.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_jagged.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_render.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_lifecycle.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_winding.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_tetmesh.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_tet_refine.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_volume.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_bricks.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_remesh.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_mesh_simplify.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_hull.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_convex_decomp.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_contact.c
  ${PROJECT_SOURCE_DIR}/src/tvdb_memory.c)
target_link_libraries(tinyvdb_mesh_ops PUBLIC tinyvdb_math)
# tinyvdb_sparse_tree depends on tinyvdb_io.h types (and tvdb_file_open at runtime)
target_link_libraries(tinyvdb_mesh_ops PUBLIC tinyvdb)
target_include_directories(tinyvdb_mesh_ops PUBLIC $<BUILD_INTERFACE:${PROJECT_SOURCE_DIR}/src>)

include(CheckCSourceCompiles)
string(TOUPPER "${TINYVDB_THREAD_BACKEND}" _tvdb_thread_backend)
if(_tvdb_thread_backend STREQUAL "AUTO" AND APPLE)
  set(_tvdb_thread_backend "GCD")
endif()
if(_tvdb_thread_backend STREQUAL "AUTO" OR _tvdb_thread_backend STREQUAL "C11" OR _tvdb_thread_backend STREQUAL "PTHREAD")
  find_package(Threads QUIET)
endif()
if(_tvdb_thread_backend STREQUAL "AUTO" OR _tvdb_thread_backend STREQUAL "C11")
  set(_tvdb_saved_required_libraries "${CMAKE_REQUIRED_LIBRARIES}")
  if(TARGET Threads::Threads)
    set(CMAKE_REQUIRED_LIBRARIES Threads::Threads)
  endif()
  check_c_source_compiles("#include <threads.h>
    int work(void *p) { return p != 0; }
    int main(void) { thrd_t t; mtx_t m; cnd_t c;
      if (mtx_init(&m, mtx_plain) != thrd_success) return 1;
      if (cnd_init(&c) != thrd_success) return 1;
      if (thrd_create(&t, work, 0) != thrd_success) return 1;
      thrd_join(t, 0); cnd_destroy(&c); mtx_destroy(&m); return 0; }" TINYVDB_HAVE_C11_THREADS)
  set(CMAKE_REQUIRED_LIBRARIES "${_tvdb_saved_required_libraries}")
  if(TINYVDB_HAVE_C11_THREADS)
    set(_tvdb_thread_backend "C11")
  elseif(_tvdb_thread_backend STREQUAL "C11")
    message(FATAL_ERROR "C11 threads are unavailable; select GCD, PTHREAD, or NONE")
  elseif(CMAKE_USE_PTHREADS_INIT)
    set(_tvdb_thread_backend "PTHREAD")
  else()
    set(_tvdb_thread_backend "NONE")
    message(WARNING "C11 threads unavailable; using serial task backend")
  endif()
endif()
if(_tvdb_thread_backend STREQUAL "C11" OR _tvdb_thread_backend STREQUAL "PTHREAD")
  if(_tvdb_thread_backend STREQUAL "PTHREAD" AND NOT CMAKE_USE_PTHREADS_INIT)
    message(FATAL_ERROR "PTHREAD requested but pthreads are unavailable")
  endif()
  if(TARGET Threads::Threads)
    target_link_libraries(tinyvdb_mesh_ops PUBLIC Threads::Threads)
  endif()
elseif(_tvdb_thread_backend STREQUAL "GCD")
  if(NOT APPLE)
    find_path(TINYVDB_DISPATCH_INCLUDE_DIR dispatch/dispatch.h)
    find_library(TINYVDB_DISPATCH_LIBRARY dispatch)
    if(NOT TINYVDB_DISPATCH_INCLUDE_DIR OR NOT TINYVDB_DISPATCH_LIBRARY)
      message(FATAL_ERROR "GCD requires libdispatch headers and runtime")
    endif()
    target_include_directories(tinyvdb_mesh_ops PRIVATE ${TINYVDB_DISPATCH_INCLUDE_DIR})
    target_link_libraries(tinyvdb_mesh_ops PUBLIC ${TINYVDB_DISPATCH_LIBRARY})
  endif()
elseif(NOT _tvdb_thread_backend STREQUAL "NONE")
  message(FATAL_ERROR "Unknown TINYVDB_THREAD_BACKEND: ${TINYVDB_THREAD_BACKEND}")
endif()
target_compile_definitions(tinyvdb_mesh_ops PUBLIC TINYVDB_THREAD_${_tvdb_thread_backend}=1)
message(STATUS "tinyvdb task backend: ${_tvdb_thread_backend}")

if(TINYVDB_OPENMP)
  find_package(OpenMP)
  if(OpenMP_C_FOUND)
    target_link_libraries(tinyvdb_mesh_ops PUBLIC OpenMP::OpenMP_C)
    target_compile_definitions(tinyvdb_mesh_ops PUBLIC TINYVDB_OPENMP_ENABLED=1)
    message(STATUS "OpenMP enabled for tinyvdb_mesh_ops (${OpenMP_C_FLAGS})")
  else()
    message(WARNING "TINYVDB_OPENMP=ON requested but OpenMP not found; building scalar")
  endif()
endif()

if(TINYVDB_SIMD)
  # x86-64 only; on other architectures the scalar fallback is used.
  if(CMAKE_SYSTEM_PROCESSOR MATCHES "x86_64|AMD64|amd64")
    if(MSVC)
      target_compile_options(tinyvdb_mesh_ops PRIVATE /arch:AVX2)
      target_compile_options(tinyvdb           PRIVATE /arch:AVX2)
    else()
      target_compile_options(tinyvdb_mesh_ops PRIVATE -msse4.2 -mavx2 -mf16c -mfma -mbmi2)
      target_compile_options(tinyvdb           PRIVATE -msse4.2 -mavx2 -mf16c -mfma -mbmi2)
    endif()
    target_compile_definitions(tinyvdb_mesh_ops PUBLIC TINYVDB_SIMD=1)
    target_compile_definitions(tinyvdb           PUBLIC TINYVDB_SIMD=1)
    message(STATUS "SIMD (SSE4.2/AVX2/F16C) enabled for tinyvdb + tinyvdb_mesh_ops")
  else()
    message(STATUS "TINYVDB_SIMD=ON but architecture is not x86-64; scalar fallback")
  endif()
endif()
set_target_properties(tinyvdb_mesh_ops PROPERTIES
  C_STANDARD 11
  C_STANDARD_REQUIRED ON
  C_EXTENSIONS OFF)

# NanoVDB support library
add_library(tinyvdb_nanovdb STATIC
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_nanovdb.c
  ${PROJECT_SOURCE_DIR}/src/tinyvdb_to_nanovdb.c)
target_include_directories(tinyvdb_nanovdb PUBLIC $<BUILD_INTERFACE:${PROJECT_SOURCE_DIR}/src>)
target_link_libraries(tinyvdb_nanovdb PRIVATE tinyvdb)
target_link_libraries(tinyvdb_nanovdb PUBLIC tinyvdb_math)

# Optional: real BLOSC1 framing (replaces the LZ4-with-fake-header fallback).
# When ON, NanoVDB-Codec=BLOSC files written by libnanovdb load correctly.
if(TINYVDB_USE_SYSTEM_BLOSC)
  find_library(BLOSC_LIBRARY NAMES blosc)
  find_path(BLOSC_INCLUDE_DIR NAMES blosc.h)
  if(BLOSC_LIBRARY AND BLOSC_INCLUDE_DIR)
    target_link_libraries(tinyvdb_nanovdb PUBLIC ${BLOSC_LIBRARY})
    target_include_directories(tinyvdb_nanovdb PUBLIC ${BLOSC_INCLUDE_DIR})
    target_compile_definitions(tinyvdb_nanovdb PUBLIC TVDB_HAVE_BLOSC)
    message(STATUS "Found libblosc: ${BLOSC_LIBRARY} (BLOSC framing enabled)")
  else()
    message(FATAL_ERROR "TINYVDB_USE_SYSTEM_BLOSC=ON but libblosc not found. "
                        "Install libblosc-dev or set TINYVDB_USE_SYSTEM_BLOSC=OFF.")
  endif()
endif()
target_include_directories(tinyvdb PUBLIC $<BUILD_INTERFACE:${PROJECT_SOURCE_DIR}/src>)
target_compile_definitions(tinyvdb PRIVATE TINYVDB_IO_IMPLEMENTATION MINIZ_NO_STDIO)

# Optional GPU backend. It does not link Vulkan/CUDA SDK libraries and does not
# require SDK headers; drivers are loaded at runtime.
if(TINYVDB_BUILD_GPU)
  find_program(TINYVDB_GLSLANG_VALIDATOR glslangValidator)
  find_program(TINYVDB_XXD_EXECUTABLE xxd)
  if(TINYVDB_GLSLANG_VALIDATOR AND TINYVDB_XXD_EXECUTABLE)
    file(MAKE_DIRECTORY ${CMAKE_CURRENT_BINARY_DIR}/generated)
    foreach(_shader csg sample sample_image sample_quadratic sparse_conv sparse_conv_map sparse_index_scatter sparse_conv_dense sdf_sphere sdf_box sdf_torus ijk_to_index index_probe points_in_grid neighbor_counts neighbor_counts_probe points_in_grid_probe morph prune coarsen refine volume_render ray_samples voxels_along_ray segments_along_ray tsdf stats levelset_check flood splat splat_quadratic points_to_mask voxelize_mark voxelize_compact hash_insert hash_compact sparse_mark sparse_erode sparse_dilate_scatter sparse_finalize merge_scatter active_coords checksum mesh_to_sdf marching_cubes scan resident_map resident_sparse resident_poisson resident_reduce stencil_scalar_scalar stencil_scalar_d csg_d sample_d mesh_to_sdf_bvh measure measure_d stencil_scalar_vec stencil_vec_scalar stencil_vec_vec mean_curvature_flow fast_sweeping_plane fast_sweeping_plane_d comp advect filter sparse_conv_strided conv_transpose_scatter gaussian_forward gaussian_backward gaussian_sh gaussian_project mcmc_relocation mcmc_noise axpy ssim sparse_conv_batched)
      set(_src ${PROJECT_SOURCE_DIR}/src/tinyvdb_gpu_${_shader}.comp)
      set(_spv ${CMAKE_CURRENT_BINARY_DIR}/generated/tinyvdb_gpu_${_shader}.spv)
      set(_tmp ${CMAKE_CURRENT_BINARY_DIR}/generated/tinyvdb_gpu_${_shader}_spv.tmp)
      set(_inc ${CMAKE_CURRENT_BINARY_DIR}/generated/tinyvdb_gpu_${_shader}_spv.inc)
      if(_shader STREQUAL "csg")
        set(_array kTvdbGpuCsgSpv)
      elseif(_shader STREQUAL "sample")
        set(_array kTvdbGpuSampleSpv)
      elseif(_shader STREQUAL "sample_image")
        set(_array kTvdbGpuSampleImageSpv)
      elseif(_shader STREQUAL "sample_quadratic")
        set(_array kTvdbGpuSampleQuadraticSpv)
      elseif(_shader STREQUAL "sparse_conv")
        set(_array kTvdbGpuSparseConvSpv)
      elseif(_shader STREQUAL "sparse_conv_map")
        set(_array kTvdbGpuSparseConvMapSpv)
      elseif(_shader STREQUAL "sparse_index_scatter")
        set(_array kTvdbGpuSparseIndexScatterSpv)
      elseif(_shader STREQUAL "sparse_conv_dense")
        set(_array kTvdbGpuSparseConvDenseSpv)
      elseif(_shader STREQUAL "sdf_sphere")
        set(_array kTvdbGpuSdfSphereSpv)
      elseif(_shader STREQUAL "sdf_box")
        set(_array kTvdbGpuSdfBoxSpv)
      elseif(_shader STREQUAL "sdf_torus")
        set(_array kTvdbGpuSdfTorusSpv)
      elseif(_shader STREQUAL "ijk_to_index")
        set(_array kTvdbGpuIjkToIndexSpv)
      elseif(_shader STREQUAL "index_probe")
        set(_array kTvdbGpuIndexProbeSpv)
      elseif(_shader STREQUAL "points_in_grid")
        set(_array kTvdbGpuPointsInGridSpv)
      elseif(_shader STREQUAL "points_in_grid_probe")
        set(_array kTvdbGpuPointsInGridProbeSpv)
      elseif(_shader STREQUAL "neighbor_counts")
        set(_array kTvdbGpuNeighborCountsSpv)
      elseif(_shader STREQUAL "neighbor_counts_probe")
        set(_array kTvdbGpuNeighborCountsProbeSpv)
      elseif(_shader STREQUAL "morph")
        set(_array kTvdbGpuMorphSpv)
      elseif(_shader STREQUAL "prune")
        set(_array kTvdbGpuPruneSpv)
      elseif(_shader STREQUAL "coarsen")
        set(_array kTvdbGpuCoarsenSpv)
      elseif(_shader STREQUAL "refine")
        set(_array kTvdbGpuRefineSpv)
      elseif(_shader STREQUAL "volume_render")
        set(_array kTvdbGpuVolumeRenderSpv)
      elseif(_shader STREQUAL "ray_samples")
        set(_array kTvdbGpuRaySamplesSpv)
      elseif(_shader STREQUAL "voxels_along_ray")
        set(_array kTvdbGpuVoxelsAlongRaySpv)
      elseif(_shader STREQUAL "segments_along_ray")
        set(_array kTvdbGpuSegmentsAlongRaySpv)
      elseif(_shader STREQUAL "tsdf")
        set(_array kTvdbGpuTsdfSpv)
      elseif(_shader STREQUAL "stats")
        set(_array kTvdbGpuStatsSpv)
      elseif(_shader STREQUAL "levelset_check")
        set(_array kTvdbGpuLevelsetCheckSpv)
      elseif(_shader STREQUAL "flood")
        set(_array kTvdbGpuFloodSpv)
      elseif(_shader STREQUAL "splat")
        set(_array kTvdbGpuSplatSpv)
      elseif(_shader STREQUAL "splat_quadratic")
        set(_array kTvdbGpuSplatQuadraticSpv)
      elseif(_shader STREQUAL "points_to_mask")
        set(_array kTvdbGpuPointsToMaskSpv)
      elseif(_shader STREQUAL "voxelize_mark")
        set(_array kTvdbGpuVoxelizeMarkSpv)
      elseif(_shader STREQUAL "voxelize_compact")
        set(_array kTvdbGpuVoxelizeCompactSpv)
      elseif(_shader STREQUAL "hash_insert")
        set(_array kTvdbGpuHashInsertSpv)
      elseif(_shader STREQUAL "hash_compact")
        set(_array kTvdbGpuHashCompactSpv)
      elseif(_shader STREQUAL "sparse_mark")
        set(_array kTvdbGpuSparseMarkSpv)
      elseif(_shader STREQUAL "sparse_erode")
        set(_array kTvdbGpuSparseErodeSpv)
      elseif(_shader STREQUAL "sparse_dilate_scatter")
        set(_array kTvdbGpuSparseDilateScatterSpv)
      elseif(_shader STREQUAL "sparse_finalize")
        set(_array kTvdbGpuSparseFinalizeSpv)
      elseif(_shader STREQUAL "merge_scatter")
        set(_array kTvdbGpuMergeScatterSpv)
      elseif(_shader STREQUAL "active_coords")
        set(_array kTvdbGpuActiveCoordsSpv)
      elseif(_shader STREQUAL "checksum")
        set(_array kTvdbGpuChecksumSpv)
      elseif(_shader STREQUAL "stencil_scalar_scalar")
        set(_array kTvdbGpuStencilScalarScalarSpv)
      elseif(_shader STREQUAL "stencil_scalar_d")
        set(_array kTvdbGpuStencilScalarDSpv)
      elseif(_shader STREQUAL "csg_d")
        set(_array kTvdbGpuCsgDSpv)
      elseif(_shader STREQUAL "sample_d")
        set(_array kTvdbGpuSampleDSpv)
      elseif(_shader STREQUAL "mesh_to_sdf_bvh")
        set(_array kTvdbGpuMeshToSdfBvhSpv)
      elseif(_shader STREQUAL "measure")
        set(_array kTvdbGpuMeasureSpv)
      elseif(_shader STREQUAL "fast_sweeping_plane_d")
        set(_array kTvdbGpuFastSweepingPlaneDSpv)
      elseif(_shader STREQUAL "filter")
        set(_array kTvdbGpuFilterSpv)
      elseif(_shader STREQUAL "advect")
        set(_array kTvdbGpuAdvectSpv)
      elseif(_shader STREQUAL "comp")
        set(_array kTvdbGpuCompSpv)
      elseif(_shader STREQUAL "measure_d")
        set(_array kTvdbGpuMeasureDSpv)
      elseif(_shader STREQUAL "stencil_scalar_vec")
        set(_array kTvdbGpuStencilScalarVecSpv)
      elseif(_shader STREQUAL "stencil_vec_scalar")
        set(_array kTvdbGpuStencilVecScalarSpv)
      elseif(_shader STREQUAL "fast_sweeping_plane")
        set(_array kTvdbGpuFastSweepingPlaneSpv)
      elseif(_shader STREQUAL "mean_curvature_flow")
        set(_array kTvdbGpuMeanCurvatureFlowSpv)
      elseif(_shader STREQUAL "stencil_vec_vec")
        set(_array kTvdbGpuStencilVecVecSpv)
      elseif(_shader STREQUAL "mesh_to_sdf")
        set(_array kTvdbGpuMeshToSdfSpv)
      elseif(_shader STREQUAL "resident_map")
        set(_array kTvdbGpuResidentMapSpv)
      elseif(_shader STREQUAL "resident_sparse")
        set(_array kTvdbGpuResidentSparseSpv)
      elseif(_shader STREQUAL "resident_poisson")
        set(_array kTvdbGpuResidentPoissonSpv)
      elseif(_shader STREQUAL "resident_reduce")
        set(_array kTvdbGpuResidentReduceSpv)
      elseif(_shader STREQUAL "scan")
        set(_array kTvdbGpuScanSpv)
      elseif(_shader STREQUAL "marching_cubes")
        set(_array kTvdbGpuMarchingCubesSpv)
      elseif(_shader STREQUAL "sparse_conv_strided")
        set(_array kTvdbGpuSparseConvStridedSpv)
      elseif(_shader STREQUAL "conv_transpose_scatter")
        set(_array kTvdbGpuConvTransposeScatterSpv)
      elseif(_shader STREQUAL "gaussian_forward")
        set(_array kTvdbGpuGaussianForwardSpv)
      elseif(_shader STREQUAL "gaussian_backward")
        set(_array kTvdbGpuGaussianBackwardSpv)
      elseif(_shader STREQUAL "gaussian_sh")
        set(_array kTvdbGpuGaussianShSpv)
      elseif(_shader STREQUAL "gaussian_project")
        set(_array kTvdbGpuGaussianProjectSpv)
      elseif(_shader STREQUAL "mcmc_relocation")
        set(_array kTvdbGpuMcmcRelocationSpv)
      elseif(_shader STREQUAL "mcmc_noise")
        set(_array kTvdbGpuMcmcNoiseSpv)
      elseif(_shader STREQUAL "axpy")
        set(_array kTvdbGpuAxpySpv)
      elseif(_shader STREQUAL "ssim")
        set(_array kTvdbGpuSsimSpv)
      elseif(_shader STREQUAL "sparse_conv_batched")
        set(_array kTvdbGpuSparseConvBatchedSpv)
      else()
        # Falling back to a neighbouring array name silently emits a .inc that
        # redefines another shader's symbol, which shows up much later as a
        # confusing redefinition or missing-symbol error. Fail here instead.
        message(FATAL_ERROR "No SPIR-V array name mapped for shader '${_shader}'. Add an elseif(_shader STREQUAL \"${_shader}\") branch above.")
      endif()
      add_custom_command(
        OUTPUT ${_inc}
        COMMAND ${TINYVDB_GLSLANG_VALIDATOR} -V ${_src} -o ${_spv}
        COMMAND ${TINYVDB_XXD_EXECUTABLE} -i ${_spv} ${_tmp}
        COMMAND ${CMAKE_COMMAND}
                -DINPUT=${_tmp}
                -DOUTPUT=${_inc}
                -DARRAY_NAME=${_array}
                -P ${PROJECT_SOURCE_DIR}/src/tinyvdb_gpu_spv.cmake
        DEPENDS ${_src} ${PROJECT_SOURCE_DIR}/src/tinyvdb_gpu_spv.cmake
        VERBATIM)
      list(APPEND TINYVDB_GPU_SHADER_INCS ${_inc})
    endforeach()
  else()
    set(TINYVDB_GPU_SHADER_INCS ${PROJECT_SOURCE_DIR}/src/tinyvdb_gpu_spv_fallback.inc)
  endif()
  add_custom_target(tinyvdb_gpu_spv DEPENDS ${TINYVDB_GPU_SHADER_INCS})
  # CUDA/HIP runtime loaders and the volumetric kernels; needs only the CPU
  # modules (vendorable on its own, see tinyvdb_gpu_compute.h).
  # The device side of the level-set sampler is a normal header so the host
  # test can compile the same code; the GPU module gets its text as a string.
  set(TINYVDB_NVDB_DEVICE_INC ${CMAKE_CURRENT_BINARY_DIR}/generated/tinyvdb_nanovdb_device_src.inc)
  add_custom_command(
    OUTPUT ${TINYVDB_NVDB_DEVICE_INC}
    COMMAND ${CMAKE_COMMAND} -DIN=${PROJECT_SOURCE_DIR}/src/tinyvdb_nanovdb_device.h
            -DOUT=${TINYVDB_NVDB_DEVICE_INC}
            -P ${PROJECT_SOURCE_DIR}/cmake/embed_c_string.cmake
    DEPENDS ${PROJECT_SOURCE_DIR}/src/tinyvdb_nanovdb_device.h
            ${PROJECT_SOURCE_DIR}/cmake/embed_c_string.cmake
    VERBATIM)
  add_custom_target(tinyvdb_nanovdb_device_src DEPENDS ${TINYVDB_NVDB_DEVICE_INC})
  add_library(tinyvdb_gpu_compute STATIC ${PROJECT_SOURCE_DIR}/src/tinyvdb_gpu_compute.c)
  add_dependencies(tinyvdb_gpu_compute tinyvdb_nanovdb_device_src)
  target_include_directories(tinyvdb_gpu_compute PUBLIC $<BUILD_INTERFACE:${PROJECT_SOURCE_DIR}/src>)
  target_include_directories(tinyvdb_gpu_compute PRIVATE ${CMAKE_CURRENT_BINARY_DIR}/generated)
  target_link_libraries(tinyvdb_gpu_compute PUBLIC tinyvdb_mesh_ops tinyvdb_nanovdb)
  if(NOT WIN32)
    target_link_libraries(tinyvdb_gpu_compute PRIVATE ${CMAKE_DL_LIBS})
  endif()
  set_target_properties(tinyvdb_gpu_compute PROPERTIES C_STANDARD 11 C_STANDARD_REQUIRED ON)
  add_library(tinyvdb_gpu STATIC ${PROJECT_SOURCE_DIR}/src/tinyvdb_gpu.c ${TINYVDB_GPU_SHADER_INCS})
  add_dependencies(tinyvdb_gpu tinyvdb_gpu_spv)
  set_source_files_properties(${TINYVDB_GPU_SHADER_INCS} PROPERTIES GENERATED TRUE HEADER_FILE_ONLY TRUE)
  target_include_directories(tinyvdb_gpu PUBLIC $<BUILD_INTERFACE:${PROJECT_SOURCE_DIR}/src>)
  target_include_directories(tinyvdb_gpu PRIVATE ${CMAKE_CURRENT_BINARY_DIR}/generated)
  target_link_libraries(tinyvdb_gpu PUBLIC tinyvdb_gpu_compute tinyvdb_mesh_ops tinyvdb_nanovdb)
  if(NOT WIN32)
    target_link_libraries(tinyvdb_gpu PRIVATE ${CMAKE_DL_LIBS})
  endif()
endif()

# When building the Python extension, static libs linked into modules must be PIC
if(TINYVDB_BUILD_PYTHON)
    set_target_properties(tinyvdb PROPERTIES POSITION_INDEPENDENT_CODE ON)
    set_target_properties(tinyvdb_mesh_ops PROPERTIES POSITION_INDEPENDENT_CODE ON)
    set_target_properties(tinyvdb_nanovdb PROPERTIES POSITION_INDEPENDENT_CODE ON)
    if(TINYVDB_BUILD_GPU)
      set_target_properties(tinyvdb_gpu tinyvdb_gpu_compute PROPERTIES POSITION_INDEPENDENT_CODE ON)
    endif()
endif()

# Force system zlib for iOS
if(IOS)
  set(TINYVDB_USE_SYSTEM_ZLIB ON CACHE INTERNAL "" FORCE)
endif()

if(TINYVDB_USE_SYSTEM_ZLIB)
  find_package(ZLIB REQUIRED)
  target_link_libraries(tinyvdb PUBLIC ZLIB::ZLIB)
  target_compile_definitions(tinyvdb PUBLIC TVDB_USE_SYSTEM_ZLIB)
endif()

# ZSTD
if(TINYVDB_USE_ZSTD)
  if(TINYVDB_USE_SYSTEM_ZSTD)
    find_package(PkgConfig QUIET)
    if(PkgConfig_FOUND)
      pkg_check_modules(ZSTD IMPORTED_TARGET libzstd)
    endif()
    if(ZSTD_FOUND)
      target_link_libraries(tinyvdb PUBLIC PkgConfig::ZSTD)
    else()
      find_library(ZSTD_LIBRARY NAMES zstd)
      find_path(ZSTD_INCLUDE_DIR NAMES zstd.h)
      if(ZSTD_LIBRARY AND ZSTD_INCLUDE_DIR)
        target_link_libraries(tinyvdb PUBLIC ${ZSTD_LIBRARY})
        target_include_directories(tinyvdb PUBLIC ${ZSTD_INCLUDE_DIR})
      else()
        message(FATAL_ERROR "System zstd not found. Install libzstd-dev or set TINYVDB_USE_SYSTEM_ZSTD=OFF")
      endif()
    endif()
  else()
    # Use bundled single-file zstd from deps/
    target_sources(tinyvdb PRIVATE ${PROJECT_SOURCE_DIR}/deps/zstd.c)
    target_include_directories(tinyvdb PUBLIC ${PROJECT_SOURCE_DIR}/deps)
  endif()
  target_compile_definitions(tinyvdb PUBLIC TVDB_USE_ZSTD)
endif()

# Tests
if(TINYVDB_BUILD_TESTS)
  enable_testing()
  # Generate an analytic level set in the build tree; no local downloads needed.
  set(TINYVDB_TEST_FIXTURE "${CMAKE_BINARY_DIR}/fixtures/sphere.vdb")
  add_executable(generate_test_fixture tests/generate_test_fixture.c)
  target_link_libraries(generate_test_fixture PRIVATE tinyvdb_mesh_ops)
  add_custom_command(OUTPUT "${TINYVDB_TEST_FIXTURE}"
    COMMAND ${CMAKE_COMMAND} -E make_directory "${CMAKE_BINARY_DIR}/fixtures"
    COMMAND generate_test_fixture "${PROJECT_SOURCE_DIR}/data/sphere-div1.vdb" "${TINYVDB_TEST_FIXTURE}"
    DEPENDS generate_test_fixture "${PROJECT_SOURCE_DIR}/data/sphere-div1.vdb"
    VERBATIM)
  add_custom_target(tinyvdb_test_fixture ALL DEPENDS "${TINYVDB_TEST_FIXTURE}")
  foreach(_test test_thread_pool test_sdf_tree test_mesh_conversion test_mesh_conversion_failure
                test_mesh_level_set test_mesh_dual test_mesh_dual_tree test_mesh_dual_patch
                test_mesh_dual_one test_mesh_dual_tree_one test_mesh_degenerate_sdf test_remesh test_tetmesh
                test_mesh_simplify test_mesh_hull test_convex_decomp test_contact
                test_tet_float_range test_graded_stencil test_volume
                test_tree_accessor)
    add_executable(${_test} ${PROJECT_SOURCE_DIR}/tests/${_test}.c)
    target_link_libraries(${_test} PRIVATE tinyvdb_mesh_ops)
    add_test(NAME ${_test} COMMAND ${_test} ${TINYVDB_TEST_FIXTURE})
  endforeach()
  add_executable(test_half_rounding tests/test_half_rounding.c)
  target_link_libraries(test_half_rounding PRIVATE tinyvdb_mesh_ops)
  add_test(NAME test_half_rounding COMMAND test_half_rounding ${TINYVDB_TEST_FIXTURE})

  if(TINYVDB_BUILD_LEAN_DIFF)
    # Opt-in Lean differential gates. Each script exits 77 (CTest "skipped",
    # not "passed") when the Lean toolchain is missing; a real checker
    # failure still fails the test. See lean/VERIFICATION.md for the coverage
    # matrix and the expected pass counters.
    add_test(NAME lean_diff
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_samples.sh)
    add_test(NAME lean_diff_mask_classify
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_mask_classify.sh)
    add_test(NAME lean_diff_half
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_half.sh)
    add_test(NAME lean_diff_godunov
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_godunov.sh)
    add_test(NAME lean_diff_fill
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_fill.sh)
    add_test(NAME lean_diff_euler
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_euler.sh)
    add_test(NAME lean_diff_fastsweep
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_fastsweep.sh)
    add_test(NAME lean_diff_csg
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_csg.sh)
    add_test(NAME lean_diff_sdf_parts
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_sdf_parts.sh)
    add_test(NAME lean_diff_proxy
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_proxy.sh)
    add_test(NAME lean_diff_convex_parts
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_convex_parts.sh)
    add_test(NAME lean_diff_contact
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_contact.sh)
    add_test(NAME lean_diff_ray_dda
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_ray_dda.sh)
    add_test(NAME lean_diff_ray_sdf
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_ray_sdf.sh)
    add_test(NAME lean_diff_collision_pipeline
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_collision_pipeline.sh)
    add_test(NAME lean_diff_convex_hull
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_convex_hull.sh)
    add_test(NAME lean_diff_meshsdf
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_meshsdf.sh)
    add_test(NAME lean_diff_treemeshsdf
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_treemeshsdf.sh)
    add_test(NAME lean_diff_meshsdf_bvh
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_meshsdf_bvh.sh)
    add_test(NAME lean_diff_meshsdf_double
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_meshsdf_double.sh)
    add_test(NAME lean_diff_meshsdf_bvh_ties
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_meshsdf_bvh_ties.sh)
    add_test(NAME lean_diff_mc_topology
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_mc_topology.sh)
    add_test(NAME lean_diff_dmc1_topology
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_dmc1_topology.sh)
    add_test(NAME lean_diff_mc_sparse_topology
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_mc_sparse_topology.sh)
    add_test(NAME lean_diff_winding
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_winding.sh)
    add_test(NAME lean_diff_mc_adapt
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_mc_adapt.sh)
    add_test(NAME lean_diff_vdbgen
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_vdbgen.sh)
    find_program(LEAN_DIFF_PYTHON python3)
    if(LEAN_DIFF_PYTHON)
      add_test(NAME lean_diff_mc_face
        COMMAND ${LEAN_DIFF_PYTHON} ${PROJECT_SOURCE_DIR}/lean/scripts/check_mc_face.py)
    endif()
    add_test(NAME lean_axioms
      COMMAND bash ${PROJECT_SOURCE_DIR}/lean/scripts/check_axioms.sh)
  endif()

  add_executable(test_graded_refine tests/test_graded_refine.c)
  target_link_libraries(test_graded_refine PRIVATE tinyvdb_mesh_ops)
  if(MSVC)
    target_compile_options(test_graded_refine PRIVATE /UNDEBUG)
  else()
    target_compile_options(test_graded_refine PRIVATE -UNDEBUG)
  endif()
  add_test(NAME test_graded_refine COMMAND test_graded_refine)
  if(_tvdb_thread_backend STREQUAL "C11")
    add_executable(test_thread_pool_failure ${PROJECT_SOURCE_DIR}/tests/test_thread_pool_failure.c)
    target_link_libraries(test_thread_pool_failure PRIVATE tinyvdb_mesh_ops)
    add_test(NAME test_thread_pool_failure COMMAND test_thread_pool_failure)
  endif()
  add_executable(test_io_ownership ${PROJECT_SOURCE_DIR}/tests/test_io_ownership.c)
  target_link_libraries(test_io_ownership PRIVATE tinyvdb_mesh_ops tinyvdb)
  add_test(NAME test_io_ownership COMMAND test_io_ownership ${TINYVDB_TEST_FIXTURE})
  add_executable(test_ops ${PROJECT_SOURCE_DIR}/tests/test_ops.c)
  target_link_libraries(test_ops PRIVATE tinyvdb_mesh_ops)
  enable_testing()
  add_test(NAME test_ops COMMAND test_ops)

  add_executable(test_poisson_contract ${PROJECT_SOURCE_DIR}/tests/test_poisson_contract.c)
  target_link_libraries(test_poisson_contract PRIVATE tinyvdb_mesh_ops tinyvdb_math)
  add_test(NAME test_poisson_contract COMMAND test_poisson_contract)

  add_executable(test_hardening ${PROJECT_SOURCE_DIR}/tests/test_hardening.c)
  target_link_libraries(test_hardening PRIVATE tinyvdb_mesh_ops)
  add_test(NAME test_hardening COMMAND test_hardening)

  # Audit regressions, one program per area (I/O, dense ops, sparse/autograd).
  foreach(_test test_audit_io test_audit_ops test_audit_sparse)
    add_executable(${_test} ${PROJECT_SOURCE_DIR}/tests/${_test}.c)
    target_link_libraries(${_test} PRIVATE tinyvdb_mesh_ops tinyvdb_nanovdb tinyvdb_math)
    target_include_directories(${_test} PRIVATE ${PROJECT_SOURCE_DIR}/src)
    add_test(NAME ${_test} COMMAND ${_test} ${TINYVDB_TEST_FIXTURE})
  endforeach()

  add_executable(test_alloc_failure ${PROJECT_SOURCE_DIR}/tests/test_alloc_failure.c)
  target_link_libraries(test_alloc_failure PRIVATE tinyvdb_mesh_ops)
  add_test(NAME test_alloc_failure COMMAND test_alloc_failure)

  # Thread-count invariance: runs every parallel op at one thread and again at the
  # widest team, and requires the results to be bit-identical. Without it, an op
  # whose output depended on how the work was split would only ever be exercised
  # at whatever thread count the host happened to default to.
  add_executable(test_threads ${PROJECT_SOURCE_DIR}/tests/test_threads.c)
  target_link_libraries(test_threads PRIVATE tinyvdb_mesh_ops tinyvdb_math)
  add_test(NAME test_threads COMMAND test_threads)

  add_executable(test_sparse_tree ${PROJECT_SOURCE_DIR}/tests/test_sparse_tree.c)
  target_link_libraries(test_sparse_tree PRIVATE tinyvdb_mesh_ops tinyvdb)
  add_test(NAME test_sparse_tree
           COMMAND test_sparse_tree ${TINYVDB_TEST_FIXTURE})

  add_executable(test_grid_from_sparse ${PROJECT_SOURCE_DIR}/tests/test_grid_from_sparse.c)
  target_link_libraries(test_grid_from_sparse PRIVATE tinyvdb_mesh_ops tinyvdb)
  add_test(NAME test_grid_from_sparse
           COMMAND test_grid_from_sparse ${TINYVDB_TEST_FIXTURE})

  add_executable(test_bricks ${PROJECT_SOURCE_DIR}/tests/test_bricks.c)
  target_link_libraries(test_bricks PRIVATE tinyvdb_mesh_ops tinyvdb)
  add_test(NAME test_bricks COMMAND test_bricks ${TINYVDB_TEST_FIXTURE})

  add_executable(test_bool_leaf_origin ${PROJECT_SOURCE_DIR}/tests/test_bool_leaf_origin.c)
  target_link_libraries(test_bool_leaf_origin PRIVATE tinyvdb_mesh_ops tinyvdb)
  add_test(NAME test_bool_leaf_origin
           COMMAND test_bool_leaf_origin ${TINYVDB_TEST_FIXTURE})

  add_executable(test_to_nanovdb_validation ${PROJECT_SOURCE_DIR}/tests/test_to_nanovdb_validation.c)
  target_link_libraries(test_to_nanovdb_validation PRIVATE tinyvdb_mesh_ops tinyvdb tinyvdb_nanovdb)
  add_test(NAME test_to_nanovdb_validation
           COMMAND test_to_nanovdb_validation ${TINYVDB_TEST_FIXTURE})

  add_executable(test_mesh_pseudo_normal ${PROJECT_SOURCE_DIR}/tests/test_mesh_pseudo_normal.c)
  target_link_libraries(test_mesh_pseudo_normal PRIVATE tinyvdb_mesh_ops tinyvdb)
  add_test(NAME test_mesh_pseudo_normal COMMAND test_mesh_pseudo_normal)

  add_executable(test_mesh_vertex_sign ${PROJECT_SOURCE_DIR}/tests/test_mesh_vertex_sign.c)
  target_link_libraries(test_mesh_vertex_sign PRIVATE tinyvdb_mesh_ops tinyvdb)
  add_test(NAME test_mesh_vertex_sign COMMAND test_mesh_vertex_sign)

  add_executable(test_simd ${PROJECT_SOURCE_DIR}/tests/test_simd.c)
  target_link_libraries(test_simd PRIVATE tinyvdb_mesh_ops)
  # Inherit the SIMD compile flags from tinyvdb_mesh_ops via PUBLIC define;
  # we also set them locally so the test exercises the same code paths.
  if(TINYVDB_SIMD AND CMAKE_SYSTEM_PROCESSOR MATCHES "x86_64|AMD64|amd64")
    if(MSVC)
      target_compile_options(test_simd PRIVATE /arch:AVX2)
    else()
      target_compile_options(test_simd PRIVATE -msse4.2 -mavx2 -mf16c -mfma -mbmi2)
    endif()
  endif()
  add_test(NAME test_simd COMMAND test_simd)

  add_executable(test_fast_sweeping ${PROJECT_SOURCE_DIR}/tests/test_fast_sweeping.c)
  target_link_libraries(test_fast_sweeping PRIVATE tinyvdb_mesh_ops)
  add_test(NAME test_fast_sweeping COMMAND test_fast_sweeping)

  add_executable(test_levelset ${PROJECT_SOURCE_DIR}/tests/test_levelset.c)
  target_link_libraries(test_levelset PRIVATE tinyvdb_mesh_ops tinyvdb_math)
  add_test(NAME test_levelset COMMAND test_levelset)

  add_executable(test_stats_ops ${PROJECT_SOURCE_DIR}/tests/test_stats_ops.c)
  target_link_libraries(test_stats_ops PRIVATE tinyvdb_mesh_ops tinyvdb_math)
  add_test(NAME test_stats_ops COMMAND test_stats_ops)

  add_executable(test_resample_advect ${PROJECT_SOURCE_DIR}/tests/test_resample_advect.c)
  target_link_libraries(test_resample_advect PRIVATE tinyvdb_mesh_ops tinyvdb_math)
  add_test(NAME test_resample_advect COMMAND test_resample_advect)

  add_executable(test_grid_index ${PROJECT_SOURCE_DIR}/tests/test_grid_index.c)
  target_link_libraries(test_grid_index PRIVATE tinyvdb_mesh_ops tinyvdb_math)
  add_test(NAME test_grid_index COMMAND test_grid_index)

  add_executable(test_jagged ${PROJECT_SOURCE_DIR}/tests/test_jagged.c)
  target_link_libraries(test_jagged PRIVATE tinyvdb_mesh_ops tinyvdb_math)
  add_test(NAME test_jagged COMMAND test_jagged)

  add_executable(test_vec3_extend ${PROJECT_SOURCE_DIR}/tests/test_vec3_extend.c)
  target_link_libraries(test_vec3_extend PRIVATE tinyvdb_mesh_ops tinyvdb)
  add_test(NAME test_vec3_extend
           COMMAND test_vec3_extend ${TINYVDB_TEST_FIXTURE})

  add_executable(test_dense_d ${PROJECT_SOURCE_DIR}/tests/test_dense_d.c)
  target_link_libraries(test_dense_d PRIVATE tinyvdb_mesh_ops tinyvdb_math)
  add_test(NAME test_dense_d COMMAND test_dense_d)

  add_executable(test_autograd ${PROJECT_SOURCE_DIR}/tests/test_autograd.c)
  target_link_libraries(test_autograd PRIVATE tinyvdb_mesh_ops tinyvdb_math)
  add_test(NAME test_autograd COMMAND test_autograd)

  add_executable(test_nanovdb_transform ${PROJECT_SOURCE_DIR}/tests/test_nanovdb_transform.c)
  target_link_libraries(test_nanovdb_transform PRIVATE tinyvdb_nanovdb tinyvdb_math)
  add_test(NAME test_nanovdb_transform COMMAND test_nanovdb_transform)

  add_executable(test_scalar_writer_audit ${PROJECT_SOURCE_DIR}/tests/test_scalar_writer_audit.c)
  target_link_libraries(test_scalar_writer_audit PRIVATE tinyvdb_mesh_ops tinyvdb)
  add_test(NAME test_scalar_writer_audit
           COMMAND test_scalar_writer_audit ${TINYVDB_TEST_FIXTURE} ${CMAKE_BINARY_DIR})

  add_executable(test_corpus_roundtrip ${PROJECT_SOURCE_DIR}/tests/test_corpus_roundtrip.c)
  target_link_libraries(test_corpus_roundtrip PRIVATE tinyvdb tinyvdb_math)
  add_test(NAME test_corpus_roundtrip
           COMMAND test_corpus_roundtrip ${PROJECT_SOURCE_DIR} ${CMAKE_BINARY_DIR})

  add_executable(test_reference_roundtrip
                 ${PROJECT_SOURCE_DIR}/tests/test_reference_roundtrip.c)
  target_link_libraries(test_reference_roundtrip PRIVATE tinyvdb tinyvdb_math)
  add_test(NAME test_reference_roundtrip
           COMMAND test_reference_roundtrip ${PROJECT_SOURCE_DIR} ${CMAKE_BINARY_DIR})
  set_tests_properties(test_reference_roundtrip PROPERTIES SKIP_RETURN_CODE 77)

  if(TINYVDB_BUILD_OPENVDB_TESTS)
    if(CMAKE_VERSION VERSION_LESS 3.8)
      message(FATAL_ERROR "C++17 OpenVDB oracle tests require CMake 3.8 or newer")
    endif()
    find_path(TINYVDB_OPENVDB_INCLUDE_DIR openvdb/openvdb.h)
    find_library(TINYVDB_OPENVDB_LIBRARY NAMES openvdb)
    if(NOT TINYVDB_OPENVDB_INCLUDE_DIR OR NOT TINYVDB_OPENVDB_LIBRARY)
      message(FATAL_ERROR "OpenVDB oracle tests require matching installed headers and library")
    endif()
    find_package(TBB REQUIRED)
    find_package(Imath CONFIG REQUIRED)
    foreach(_oracle test_tree_openvdb test_sparse_tools_openvdb test_mesh_level_set_openvdb test_remesh_openvdb test_io_openvdb)
      add_executable(${_oracle} tests/${_oracle}.cc)
      set_target_properties(${_oracle} PROPERTIES CXX_STANDARD 17 CXX_STANDARD_REQUIRED ON)
      # OpenVDB's headers need exceptions and RTTI, which the project's C++
      # flags disable; the oracles are the only C++ that includes them.
      if(CMAKE_CXX_COMPILER_ID MATCHES "GNU|Clang")
        target_compile_options(${_oracle} PRIVATE -fexceptions -frtti)
      endif()
      target_include_directories(${_oracle} PRIVATE ${TINYVDB_OPENVDB_INCLUDE_DIR})
      target_link_libraries(${_oracle} PRIVATE tinyvdb_mesh_ops tinyvdb_nanovdb ${TINYVDB_OPENVDB_LIBRARY} TBB::tbb Imath::Imath)
      add_test(NAME ${_oracle} COMMAND ${_oracle})
    endforeach()
  endif()
  add_executable(test_tree_maintenance tests/test_tree_maintenance.c)
  add_executable(test_sparse_tools tests/test_sparse_tools.c)
  target_link_libraries(test_sparse_tools PRIVATE tinyvdb_mesh_ops tinyvdb_math)
  add_test(NAME test_sparse_tools COMMAND test_sparse_tools)
  add_executable(test_sparse_tools_failure tests/test_sparse_tools_failure.c)
  target_link_libraries(test_sparse_tools_failure PRIVATE tinyvdb_mesh_ops tinyvdb_math)
  add_test(NAME test_sparse_tools_failure COMMAND test_sparse_tools_failure)
  target_link_libraries(test_tree_maintenance PRIVATE tinyvdb_mesh_ops tinyvdb_math)
  add_test(NAME test_tree_maintenance COMMAND test_tree_maintenance ${TINYVDB_TEST_FIXTURE})
  add_executable(test_tree_failure tests/test_tree_failure.c)
  target_link_libraries(test_tree_failure PRIVATE tinyvdb_mesh_ops tinyvdb_math)
  add_test(NAME test_tree_failure COMMAND test_tree_failure ${TINYVDB_TEST_FIXTURE})
  add_executable(test_gaussian_failure tests/test_gaussian_failure.c)
  target_link_libraries(test_gaussian_failure PRIVATE tinyvdb tinyvdb_math)
  add_test(NAME test_gaussian_failure COMMAND test_gaussian_failure)
  add_executable(test_gaussian_raster tests/test_gaussian_raster.c)
  target_link_libraries(test_gaussian_raster PRIVATE tinyvdb_nanovdb tinyvdb_math)
  add_test(NAME test_gaussian_raster COMMAND test_gaussian_raster)
  add_executable(test_gaussian_project tests/test_gaussian_project.c)
  target_link_libraries(test_gaussian_project PRIVATE tinyvdb_nanovdb tinyvdb_math)
  add_test(NAME test_gaussian_project COMMAND test_gaussian_project)

  add_executable(test_gaussian_backward
                 ${PROJECT_SOURCE_DIR}/tests/test_gaussian_backward.c)
  target_link_libraries(test_gaussian_backward PRIVATE tinyvdb_nanovdb tinyvdb_math)
  target_include_directories(test_gaussian_backward PRIVATE
                              ${PROJECT_SOURCE_DIR}/src)
  add_test(NAME test_gaussian_backward COMMAND test_gaussian_backward)

  add_executable(test_nanovdb_device tests/test_nanovdb_device.c)
  target_link_libraries(test_nanovdb_device PRIVATE tinyvdb_nanovdb tinyvdb_mesh_ops tinyvdb_math)
  target_include_directories(test_nanovdb_device PRIVATE ${PROJECT_SOURCE_DIR}/src)
  add_test(NAME test_nanovdb_device COMMAND test_nanovdb_device)

  add_executable(test_nanovdb_reference
                 ${PROJECT_SOURCE_DIR}/tests/test_nanovdb_reference.c)
  target_link_libraries(test_nanovdb_reference PRIVATE
                        tinyvdb_nanovdb tinyvdb tinyvdb_math)
  target_include_directories(test_nanovdb_reference PRIVATE
                              ${PROJECT_SOURCE_DIR}/src)
  add_test(NAME test_nanovdb_reference
           COMMAND test_nanovdb_reference ${PROJECT_SOURCE_DIR})

  # Writer/reader agreement. Regression test for the version, name_size and
  # encoded-size mismatches that made every written file unreadable.
  add_executable(test_nanovdb_roundtrip
                 ${PROJECT_SOURCE_DIR}/tests/test_nanovdb_roundtrip.c)
  target_link_libraries(test_nanovdb_roundtrip PRIVATE
                        tinyvdb_nanovdb tinyvdb tinyvdb_math)
  target_include_directories(test_nanovdb_roundtrip PRIVATE
                             ${PROJECT_SOURCE_DIR}/src)
  add_test(NAME test_nanovdb_roundtrip
           COMMAND test_nanovdb_roundtrip ${PROJECT_SOURCE_DIR})

  if(TINYVDB_BUILD_GPU)
    add_executable(test_gpu_marching_cubes ${PROJECT_SOURCE_DIR}/tests/test_gpu_marching_cubes.c)
    target_link_libraries(test_gpu_marching_cubes PRIVATE tinyvdb_gpu tinyvdb_mesh_ops)
    add_test(NAME test_gpu_marching_cubes COMMAND test_gpu_marching_cubes)
    add_test(NAME test_gpu_marching_cubes_cuda COMMAND test_gpu_marching_cubes cuda)
    add_test(NAME test_gpu_marching_cubes_hip COMMAND test_gpu_marching_cubes hip)
    set_tests_properties(test_gpu_marching_cubes test_gpu_marching_cubes_cuda test_gpu_marching_cubes_hip PROPERTIES SKIP_RETURN_CODE 77)
    add_executable(test_gpu_resident_sparse ${PROJECT_SOURCE_DIR}/tests/test_gpu_resident_sparse.c)
    target_link_libraries(test_gpu_resident_sparse PRIVATE tinyvdb_gpu tinyvdb_mesh_ops)
    add_test(NAME test_gpu_resident_sparse COMMAND test_gpu_resident_sparse)
    add_test(NAME test_gpu_resident_sparse_cuda COMMAND test_gpu_resident_sparse cuda)
    add_test(NAME test_gpu_resident_sparse_hip COMMAND test_gpu_resident_sparse hip)
    set_tests_properties(test_gpu_resident_sparse test_gpu_resident_sparse_cuda test_gpu_resident_sparse_hip PROPERTIES SKIP_RETURN_CODE 77)
    add_executable(test_gpu_resident_poisson ${PROJECT_SOURCE_DIR}/tests/test_gpu_resident_poisson.c)
    target_link_libraries(test_gpu_resident_poisson PRIVATE tinyvdb_gpu tinyvdb_mesh_ops)
    add_test(NAME test_gpu_resident_poisson COMMAND test_gpu_resident_poisson)
    add_test(NAME test_gpu_resident_poisson_cuda COMMAND test_gpu_resident_poisson cuda)
    add_test(NAME test_gpu_resident_poisson_hip COMMAND test_gpu_resident_poisson hip)
    set_tests_properties(test_gpu_resident_poisson test_gpu_resident_poisson_cuda test_gpu_resident_poisson_hip PROPERTIES SKIP_RETURN_CODE 77)
    add_executable(test_gpu_resident ${PROJECT_SOURCE_DIR}/tests/test_gpu_resident.c)
    target_link_libraries(test_gpu_resident PRIVATE tinyvdb_gpu tinyvdb_mesh_ops)
    add_test(NAME test_gpu_resident COMMAND test_gpu_resident)
    add_test(NAME test_gpu_resident_cuda COMMAND test_gpu_resident cuda)
    add_test(NAME test_gpu_resident_hip COMMAND test_gpu_resident hip)
    set_tests_properties(test_gpu_resident test_gpu_resident_cuda test_gpu_resident_hip PROPERTIES SKIP_RETURN_CODE 77)
    add_executable(test_gpu_backend ${PROJECT_SOURCE_DIR}/tests/test_gpu_backend.c)
    target_link_libraries(test_gpu_backend PRIVATE tinyvdb_gpu tinyvdb_mesh_ops tinyvdb_nanovdb tinyvdb_math)
    add_executable(test_gpu_volumetric ${PROJECT_SOURCE_DIR}/tests/test_gpu_volumetric.c)
    target_link_libraries(test_gpu_volumetric PRIVATE tinyvdb_gpu tinyvdb_mesh_ops tinyvdb_math)
    add_test(NAME test_gpu_volumetric_cuda COMMAND test_gpu_volumetric cuda)
    add_test(NAME test_gpu_volumetric_hip COMMAND test_gpu_volumetric hip)
    set_tests_properties(test_gpu_volumetric_cuda test_gpu_volumetric_hip PROPERTIES SKIP_RETURN_CODE 77)
    add_test(NAME test_gpu_backend COMMAND test_gpu_backend)
    add_test(NAME test_gpu_backend_hip COMMAND test_gpu_backend hip)
    set_tests_properties(test_gpu_backend test_gpu_backend_hip PROPERTIES SKIP_RETURN_CODE 77)

    add_executable(test_gpu_failures ${PROJECT_SOURCE_DIR}/tests/test_gpu_failures.c)
    add_dependencies(test_gpu_failures tinyvdb_gpu_spv)
    target_include_directories(test_gpu_failures PRIVATE ${CMAKE_CURRENT_BINARY_DIR}/generated)
    target_link_libraries(test_gpu_failures PRIVATE tinyvdb_gpu_compute tinyvdb_mesh_ops tinyvdb_nanovdb ${CMAKE_DL_LIBS})
    add_test(NAME test_gpu_failures COMMAND test_gpu_failures)

    add_executable(test_gpu_deferred ${PROJECT_SOURCE_DIR}/tests/test_gpu_deferred.c)
    add_dependencies(test_gpu_deferred tinyvdb_gpu_spv)
    target_link_libraries(test_gpu_deferred PRIVATE tinyvdb_gpu)
    if(TINYVDB_GLSLANG_VALIDATOR AND TINYVDB_XXD_EXECUTABLE)
      target_include_directories(test_gpu_deferred PRIVATE ${CMAKE_CURRENT_BINARY_DIR}/generated)
      target_compile_definitions(test_gpu_deferred PRIVATE TVDB_TEST_GENERATED_SPV=1)
    endif()
    add_test(NAME test_gpu_deferred COMMAND test_gpu_deferred)
    set_tests_properties(test_gpu_deferred PROPERTIES SKIP_RETURN_CODE 77)

    # Checks the hand-declared Vulkan ABI in src/tinyvdb_gpu.c against the real
    # <vulkan/vulkan.h>. Skips itself when the SDK headers are not installed,
    # since not requiring them is why the ABI is declared by hand.
    # The SPIR-V fallback include is hand-maintained and is the only shader source
    # when glslangValidator is absent, so a shader mapped but not declared there
    # breaks exactly one build configuration. Checked in both.
    add_test(NAME test_spv_fallback_consistent
             COMMAND ${CMAKE_COMMAND}
                     -DGVK_CMAKE=${PROJECT_SOURCE_DIR}/CMakeLists.txt
                     -DGVK_FALLBACK=${PROJECT_SOURCE_DIR}/src/tinyvdb_gpu_spv_fallback.inc
                     -P ${PROJECT_SOURCE_DIR}/cmake/check_spv_fallback.cmake)

    add_executable(test_gpu_measure ${PROJECT_SOURCE_DIR}/tests/test_gpu_measure.c)
    target_link_libraries(test_gpu_measure PRIVATE tinyvdb_gpu tinyvdb_mesh_ops tinyvdb_nanovdb tinyvdb_math)
    target_include_directories(test_gpu_measure PRIVATE ${PROJECT_SOURCE_DIR}/src)
    add_test(NAME test_gpu_measure COMMAND test_gpu_measure)
    add_test(NAME test_gpu_measure_cuda COMMAND test_gpu_measure cuda)
    add_test(NAME test_gpu_measure_hip COMMAND test_gpu_measure hip)
    set_tests_properties(test_gpu_measure test_gpu_measure_cuda test_gpu_measure_hip PROPERTIES SKIP_RETURN_CODE 77)

    add_executable(test_gpu_filter ${PROJECT_SOURCE_DIR}/tests/test_gpu_filter.c)
    target_link_libraries(test_gpu_filter PRIVATE tinyvdb_gpu tinyvdb_mesh_ops tinyvdb_nanovdb tinyvdb_math)
    target_include_directories(test_gpu_filter PRIVATE ${PROJECT_SOURCE_DIR}/src)
    add_test(NAME test_gpu_filter COMMAND test_gpu_filter)
    add_test(NAME test_gpu_filter_cuda COMMAND test_gpu_filter cuda)
    add_test(NAME test_gpu_filter_hip COMMAND test_gpu_filter hip)
    set_tests_properties(test_gpu_filter test_gpu_filter_cuda test_gpu_filter_hip PROPERTIES SKIP_RETURN_CODE 77)

    add_executable(test_gpu_advect ${PROJECT_SOURCE_DIR}/tests/test_gpu_advect.c)
    target_link_libraries(test_gpu_advect PRIVATE tinyvdb_gpu tinyvdb_mesh_ops tinyvdb_nanovdb tinyvdb_math)
    target_include_directories(test_gpu_advect PRIVATE ${PROJECT_SOURCE_DIR}/src)
    add_test(NAME test_gpu_advect COMMAND test_gpu_advect)
    add_test(NAME test_gpu_advect_cuda COMMAND test_gpu_advect cuda)
    add_test(NAME test_gpu_advect_hip COMMAND test_gpu_advect hip)
    set_tests_properties(test_gpu_advect test_gpu_advect_cuda test_gpu_advect_hip PROPERTIES SKIP_RETURN_CODE 77)

    add_executable(test_gpu_comp ${PROJECT_SOURCE_DIR}/tests/test_gpu_comp.c)
    target_link_libraries(test_gpu_comp PRIVATE tinyvdb_gpu tinyvdb_mesh_ops tinyvdb_nanovdb tinyvdb_math)
    target_include_directories(test_gpu_comp PRIVATE ${PROJECT_SOURCE_DIR}/src)
    add_test(NAME test_gpu_comp COMMAND test_gpu_comp)
    add_test(NAME test_gpu_comp_cuda COMMAND test_gpu_comp cuda)
    add_test(NAME test_gpu_comp_hip COMMAND test_gpu_comp hip)
    set_tests_properties(test_gpu_comp test_gpu_comp_cuda test_gpu_comp_hip PROPERTIES SKIP_RETURN_CODE 77)

    add_executable(test_gpu_ops_audit ${PROJECT_SOURCE_DIR}/tests/test_gpu_ops_audit.c)
    target_link_libraries(test_gpu_ops_audit PRIVATE tinyvdb_gpu tinyvdb_mesh_ops tinyvdb_math)
    add_test(NAME test_gpu_ops_audit COMMAND test_gpu_ops_audit)
    add_test(NAME test_gpu_ops_audit_cuda COMMAND test_gpu_ops_audit cuda)
    add_test(NAME test_gpu_ops_audit_hip COMMAND test_gpu_ops_audit hip)
    set_tests_properties(test_gpu_ops_audit test_gpu_ops_audit_cuda test_gpu_ops_audit_hip PROPERTIES SKIP_RETURN_CODE 77)

    add_executable(test_gpu_poisson ${PROJECT_SOURCE_DIR}/tests/test_gpu_poisson.c)
    target_link_libraries(test_gpu_poisson PRIVATE tinyvdb_gpu tinyvdb_mesh_ops tinyvdb_math)
    add_test(NAME test_gpu_poisson COMMAND test_gpu_poisson)
    add_test(NAME test_gpu_poisson_cuda COMMAND test_gpu_poisson cuda)
    add_test(NAME test_gpu_poisson_hip COMMAND test_gpu_poisson hip)
    set_tests_properties(test_gpu_poisson test_gpu_poisson_cuda test_gpu_poisson_hip PROPERTIES SKIP_RETURN_CODE 77)

    add_executable(test_vk_abi ${PROJECT_SOURCE_DIR}/tests/test_vk_abi.c)
    add_test(NAME test_vk_abi COMMAND test_vk_abi ${PROJECT_SOURCE_DIR}/src/tinyvdb_gpu.c)

    # Resource-lifetime gate. The parity suite calls each op a handful of times,
    # so it cannot catch descriptor-pool exhaustion or a per-dispatch device
    # object leak; both of those shipped once and were found only by looping.
    add_executable(test_gpu_pde ${PROJECT_SOURCE_DIR}/tests/test_gpu_pde.c)
    target_link_libraries(test_gpu_pde PRIVATE tinyvdb_gpu tinyvdb_mesh_ops tinyvdb_nanovdb tinyvdb_math)
    add_test(NAME test_gpu_pde COMMAND test_gpu_pde)
    set_tests_properties(test_gpu_pde PROPERTIES SKIP_RETURN_CODE 77)
    add_test(NAME test_gpu_pde_cuda COMMAND test_gpu_pde c)
    add_test(NAME test_gpu_pde_hip COMMAND test_gpu_pde hip)
    set_tests_properties(test_gpu_pde_cuda test_gpu_pde_hip PROPERTIES SKIP_RETURN_CODE 77)

    add_executable(test_gpu_fp64 ${PROJECT_SOURCE_DIR}/tests/test_gpu_fp64.c)
    target_link_libraries(test_gpu_fp64 PRIVATE tinyvdb_gpu tinyvdb_mesh_ops tinyvdb_nanovdb tinyvdb_math)
    add_test(NAME test_gpu_fp64 COMMAND test_gpu_fp64)
    set_tests_properties(test_gpu_fp64 PROPERTIES SKIP_RETURN_CODE 77)
    add_test(NAME test_gpu_fp64_cuda COMMAND test_gpu_fp64 c)
    add_test(NAME test_gpu_fp64_hip COMMAND test_gpu_fp64 hip)
    set_tests_properties(test_gpu_fp64_cuda test_gpu_fp64_hip PROPERTIES SKIP_RETURN_CODE 77)

    add_executable(test_gpu_external_device ${PROJECT_SOURCE_DIR}/tests/test_gpu_external_device.c)
    target_link_libraries(test_gpu_external_device PRIVATE tinyvdb_gpu tinyvdb_mesh_ops tinyvdb_nanovdb tinyvdb_math)
    add_test(NAME test_gpu_external_device COMMAND test_gpu_external_device)
    set_tests_properties(test_gpu_external_device PROPERTIES SKIP_RETURN_CODE 77)

    add_executable(test_gpu_resident_record ${PROJECT_SOURCE_DIR}/tests/test_gpu_resident_record.c)
    add_dependencies(test_gpu_resident_record tinyvdb_gpu_spv)
    target_link_libraries(test_gpu_resident_record PRIVATE tinyvdb_gpu)
    if(TINYVDB_GLSLANG_VALIDATOR AND TINYVDB_XXD_EXECUTABLE)
      target_include_directories(test_gpu_resident_record PRIVATE ${CMAKE_CURRENT_BINARY_DIR}/generated)
      target_compile_definitions(test_gpu_resident_record PRIVATE TVDB_TEST_GENERATED_SPV=1)
    endif()
    add_test(NAME test_gpu_resident_record COMMAND test_gpu_resident_record)
    set_tests_properties(test_gpu_resident_record PROPERTIES SKIP_RETURN_CODE 77)
    add_executable(test_gpu_lifetime ${PROJECT_SOURCE_DIR}/tests/test_gpu_lifetime.c)
    target_link_libraries(test_gpu_lifetime PRIVATE tinyvdb_gpu tinyvdb_mesh_ops tinyvdb_nanovdb tinyvdb_math)
    add_test(NAME test_gpu_lifetime COMMAND test_gpu_lifetime 400)
    set_tests_properties(test_gpu_lifetime PROPERTIES SKIP_RETURN_CODE 77)

    # Wavefront-parallel fast sweeping. Every case must match the serial
    # Gauss-Seidel reference within the sqrt tolerance, not merely converge to
    # something plausible: a wrong plane order still produces a smooth field.
    # mesh_to_sdf on meshes with enough faces to matter. The suite's own check is
    # a 4-face tetrahedron with a 10% sign allowance, which cannot distinguish a
    # working kernel from a broken one.
    add_executable(test_gpu_mesh_to_sdf ${PROJECT_SOURCE_DIR}/tests/test_gpu_mesh_to_sdf.c)
    target_link_libraries(test_gpu_mesh_to_sdf PRIVATE tinyvdb_gpu tinyvdb_mesh_ops tinyvdb_nanovdb tinyvdb_math)
    add_test(NAME test_gpu_mesh_to_sdf COMMAND test_gpu_mesh_to_sdf)
    set_tests_properties(test_gpu_mesh_to_sdf PROPERTIES SKIP_RETURN_CODE 77)
    add_test(NAME test_gpu_mesh_to_sdf_cuda COMMAND test_gpu_mesh_to_sdf c)
    add_test(NAME test_gpu_mesh_to_sdf_hip COMMAND test_gpu_mesh_to_sdf hip)
    set_tests_properties(test_gpu_mesh_to_sdf_cuda test_gpu_mesh_to_sdf_hip PROPERTIES SKIP_RETURN_CODE 77)

    # The index-map paths. The 44-case suite's active set is 64 voxels, below
    # TVDB_INDEX_MAP_MIN_ACTIVE, so on both backends it always takes the linear
    # scan and the map is never checked against the CPU. This covers it.
    add_executable(test_gpu_hash_publish tests/test_gpu_hash_publish.c)
    target_link_libraries(test_gpu_hash_publish PRIVATE tinyvdb_gpu tinyvdb_math)
    add_test(NAME test_gpu_hash_publish COMMAND test_gpu_hash_publish)
    add_test(NAME test_gpu_hash_publish_cuda COMMAND test_gpu_hash_publish c)
    add_test(NAME test_gpu_hash_publish_hip COMMAND test_gpu_hash_publish hip)
    set_tests_properties(test_gpu_hash_publish test_gpu_hash_publish_cuda test_gpu_hash_publish_hip PROPERTIES SKIP_RETURN_CODE 77)

    add_executable(test_gpu_index_map ${PROJECT_SOURCE_DIR}/tests/test_gpu_index_map.c)
    target_link_libraries(test_gpu_index_map PRIVATE tinyvdb_gpu tinyvdb_mesh_ops tinyvdb_nanovdb tinyvdb_math)
    add_test(NAME test_gpu_index_map COMMAND test_gpu_index_map)
    set_tests_properties(test_gpu_index_map PROPERTIES SKIP_RETURN_CODE 77)
    add_test(NAME test_gpu_index_map_cuda COMMAND test_gpu_index_map c)
    add_test(NAME test_gpu_index_map_hip COMMAND test_gpu_index_map hip)
    set_tests_properties(test_gpu_index_map_cuda test_gpu_index_map_hip PROPERTIES SKIP_RETURN_CODE 77)

    add_executable(test_gpu_fast_sweeping ${PROJECT_SOURCE_DIR}/tests/test_gpu_fast_sweeping.c)
    target_link_libraries(test_gpu_fast_sweeping PRIVATE tinyvdb_gpu tinyvdb_mesh_ops tinyvdb_nanovdb tinyvdb_math)
    add_test(NAME test_gpu_fast_sweeping COMMAND test_gpu_fast_sweeping)
    set_tests_properties(test_gpu_fast_sweeping PROPERTIES SKIP_RETURN_CODE 77)
    add_test(NAME test_gpu_fast_sweeping_cuda COMMAND test_gpu_fast_sweeping c)
    add_test(NAME test_gpu_fast_sweeping_hip COMMAND test_gpu_fast_sweeping hip)
    set_tests_properties(test_gpu_fast_sweeping_cuda test_gpu_fast_sweeping_hip PROPERTIES SKIP_RETURN_CODE 77)
  endif()

  if(TINYVDB_BUILD_PYTHON)
    if(Python3_EXECUTABLE)
      add_test(NAME test_tree_python COMMAND ${Python3_EXECUTABLE} ${PROJECT_SOURCE_DIR}/tests/test_tree_python.py)
      add_test(NAME test_sparse_tools_python COMMAND ${Python3_EXECUTABLE} ${PROJECT_SOURCE_DIR}/tests/test_sparse_tools_python.py)
      set_tests_properties(test_sparse_tools_python PROPERTIES ENVIRONMENT "PYTHONPATH=${CMAKE_BINARY_DIR};TINYVDB_TEST_FIXTURE=${TINYVDB_TEST_FIXTURE}")
      set_tests_properties(test_tree_python PROPERTIES ENVIRONMENT "PYTHONPATH=${CMAKE_BINARY_DIR};TINYVDB_TEST_FIXTURE=${TINYVDB_TEST_FIXTURE}")
      add_test(NAME test_bridge_ops_py
               COMMAND ${Python3_EXECUTABLE} ${PROJECT_SOURCE_DIR}/tests/test_bridge_ops.py)
      set_tests_properties(test_bridge_ops_py PROPERTIES
        WORKING_DIRECTORY ${PROJECT_SOURCE_DIR}
        ENVIRONMENT "PYTHONPATH=${CMAKE_BINARY_DIR};TINYVDB_TEST_FIXTURE=${TINYVDB_TEST_FIXTURE}")
    endif()
  endif()
endif()

# Performance harness. Not a ctest: it is a measurement tool, and a slow
# machine should not fail the suite. Build with -DTINYVDB_BUILD_BENCH=ON.
if(TINYVDB_BUILD_BENCH AND TINYVDB_BUILD_GPU)
  add_executable(bench_gpu_resident ${PROJECT_SOURCE_DIR}/tests/bench_gpu_resident.c)
  target_link_libraries(bench_gpu_resident PRIVATE tinyvdb_gpu tinyvdb_mesh_ops)
  add_executable(bench_gpu_poisson ${PROJECT_SOURCE_DIR}/tests/bench_gpu_poisson.c)
  target_link_libraries(bench_gpu_poisson PRIVATE tinyvdb_gpu tinyvdb_mesh_ops)
endif()

if(TINYVDB_BUILD_BENCH)
  add_executable(bench_tree_review tests/bench_tree_review.c)
  target_link_libraries(bench_tree_review PRIVATE tinyvdb_mesh_ops tinyvdb_nanovdb tinyvdb_math)
  add_executable(bench_mesh_conversion ${PROJECT_SOURCE_DIR}/tests/bench_mesh_conversion.c)
  target_link_libraries(bench_mesh_conversion PRIVATE tinyvdb_mesh_ops)
  add_executable(bench_sdf_tree ${PROJECT_SOURCE_DIR}/tests/bench_sdf_tree.c)
  target_link_libraries(bench_sdf_tree PRIVATE tinyvdb_mesh_ops)
  add_executable(bench_volumetric ${PROJECT_SOURCE_DIR}/tests/bench_volumetric.c)
  target_link_libraries(bench_volumetric PRIVATE tinyvdb_mesh_ops tinyvdb_math)
  if(TINYVDB_BUILD_GPU)
    target_link_libraries(bench_volumetric PRIVATE tinyvdb_gpu)
    target_compile_definitions(bench_volumetric PRIVATE TVDB_BENCH_GPU)
  endif()
  add_executable(bench_tinyvdb ${PROJECT_SOURCE_DIR}/tests/bench_tinyvdb.c)
  target_link_libraries(bench_tinyvdb PRIVATE
                        tinyvdb_nanovdb tinyvdb_mesh_ops tinyvdb tinyvdb_math)
  target_include_directories(bench_tinyvdb PRIVATE ${PROJECT_SOURCE_DIR}/src)
endif()

# Examples
option(TINYVDB_BUILD_HULL_TOOL "Build the tvdb_hull simplified hull command-line tool" ON)
if(TINYVDB_BUILD_HULL_TOOL)
  add_executable(tvdb_hull ${PROJECT_SOURCE_DIR}/examples/hull/tvdb_hull.c)
  target_link_libraries(tvdb_hull PRIVATE tinyvdb_mesh_ops)
endif()

if(TINYVDB_BUILD_EXAMPLES)
  add_subdirectory(examples/vdbdump)
  add_subdirectory(examples/nanovdbdump)
  add_subdirectory(examples/nanovdb_test)
  if(TINYVDB_BUILD_TVDBVIEW)
    add_subdirectory(examples/tvdbview)
  endif()
endif()

# vdbrender (volume path tracer)
if(TINYVDB_BUILD_VDBRENDER)
  add_subdirectory(examples/vdbrender)
endif()

# Python extension
if(TINYVDB_BUILD_PYTHON)
    add_subdirectory(python)
endif()

# [VisualStudio]
if(WIN32)
  set_property(DIRECTORY PROPERTY VS_STARTUP_PROJECT tinyvdb)
endif()
