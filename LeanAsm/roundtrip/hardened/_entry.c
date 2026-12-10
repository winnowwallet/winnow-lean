__attribute__((noinline)) void* lean_alloc_small_object_core(unsigned sz, unsigned tid) { (void)sz; (void)tid; return (void*)0; }
__attribute__((noinline)) void lean_dec_ref_cold(void* p) { (void)p; }
__attribute__((noinline)) void mi_free(void* p) { (void)p; }
__attribute__((noinline)) void free(void* p) { (void)p; }
void _rt_start(void) {}
