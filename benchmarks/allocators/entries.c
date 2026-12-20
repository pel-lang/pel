#include "alloc.h"

#ifdef PER_ELEMENT
extern allocate_fn heap_allocate;
extern release_fn heap_release;
extern resize_fn heap_resize8;
allocate_fn *const acquire = heap_allocate;
release_fn *const retire = heap_release;
resize_fn *const relocate = heap_resize8;
const size_t unit_bytes = 1;
#else
extern allocate_fn extents_allocate8;
extern release_fn extents_release8;
extern resize_fn extents_resize8;
allocate_fn *const acquire = extents_allocate8;
release_fn *const retire = extents_release8;
resize_fn *const relocate = extents_resize8;
const size_t unit_bytes = 64;
#endif
