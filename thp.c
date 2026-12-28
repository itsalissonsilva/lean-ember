#define _GNU_SOURCE
#include <dlfcn.h>
#include <stddef.h>
#include <stdint.h>
#include <sys/mman.h>
#define H (2UL<<20)
static void*adv(void*p,size_t n){ if(p&&n>=2*H){uintptr_t a=((uintptr_t)p+H-1)&~(H-1),e=((uintptr_t)p+n)&~(H-1); if(e>a) madvise((void*)a,e-a,MADV_HUGEPAGE);} return p;}
static size_t mx(size_t a,size_t b){return a>b?a:b;}
void*_ZN1M7AsyncRT15TCMallocGlobals6tc_newEmm(size_t a,size_t b){static void*(*r)(size_t,size_t); if(!r) r=dlsym(RTLD_NEXT,"_ZN1M7AsyncRT15TCMallocGlobals6tc_newEmm"); return adv(r(a,b),mx(a,b));}
void*_ZN1M7AsyncRT15TCMallocGlobals6tc_newEmmm(size_t a,size_t b,size_t c){static void*(*r)(size_t,size_t,size_t); if(!r) r=dlsym(RTLD_NEXT,"_ZN1M7AsyncRT15TCMallocGlobals6tc_newEmmm"); return adv(r(a,b,c),mx(a,b));}
void*_ZN1M12alignedAllocEmm(size_t a,size_t b){static void*(*r)(size_t,size_t); if(!r) r=dlsym(RTLD_NEXT,"_ZN1M12alignedAllocEmm"); return adv(r(a,b),mx(a,b));}
