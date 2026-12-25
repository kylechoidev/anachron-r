/* A Win32 program that is split into DLLs (Visual C++ 5 and 6: CL loads the front end and the code generator).
 * Included by pass.c when a build defines PE_MODULES. Every module sits at the base the build lifted it for; the host
 * loads and relocates it, binds module imports to module exports, and serves the rest from api(). */
#include "modtab.h"
#include "fault.h"
#include <errno.h>
#define MAXMOD 16
#define MAXSTUB 768
#define TRAMP (STUB + 4 * MAXSTUB)      /* a DllMain returns here */
#define SEH_TRAMP (TRAMP + 4)           /* an exception handler returns here while searching */
#define UNWIND_TRAMP (TRAMP + 8)        /* and here while unwinding */
#define CMDW 0x1f8000u                  /* the command line in UTF-16 */
#define K32 0x7ff00000u                 /* handle of the DLLs the host itself stands in for */

static struct { uint32_t base, size, entry, rsrc, tls, expdir, expsize; int dll, started; } md[MAXMOD];
static char stubs[MAXSTUB][64]; static int nstubs;
static struct { uint32_t ret, val; } pend[64]; static int npend;

/* ---- Cooperative single-threaded Win32 scheduler (for VC2012 c2.dll 4-worker pool) ---- */
#define MAX_GT 16
#define MAX_EV 64
#define EV_BASE 0x00710000u
#define TH_BASE 0x00730000u
#define GT_STACK_SZ 0x100000u
#define GT_TRAMP (TRAMP + 16)

static struct { int used, manual, signaled; } gt_ev[MAX_EV];
static int gt_nev;
static struct {
    int used, state; /* 0=empty, 1=runnable, 2=blocked, 3=done */
    uint32_t tid, hthread, wait_n, wait_all, wait_sp, wait_ret, wait_pop, wait_handles[16];
    uint32_t tls[64], tls_arr, stack_top;
    uint8_t teb_head[0x40];
    CPU cpu;
} gt_thr[MAX_GT];
static int gt_nthr = 1, gt_cur = 0;
static uint32_t gt_tls_arr_main;
static int gt_tls_slots;
static struct { uint32_t base, raw_src, raw_sz, tot_sz; } gt_tls_mods[MAXMOD];
static int gt_inited;

static uint32_t take(uint32_t len, uint32_t align);

static void gt_init_main(void) {
    if (gt_inited) return;
    gt_inited = 1;
    gt_thr[0].used = 1; gt_thr[0].state = 1; gt_thr[0].tid = 1;
    gt_thr[0].hthread = TH_BASE; gt_thr[0].tls_arr = gt_tls_arr_main;
}
static int gt_is_signaled(uint32_t h) {
    if (h - EV_BASE < (uint32_t)gt_nev) return gt_ev[h - EV_BASE].signaled;
    if (h - TH_BASE < (uint32_t)gt_nthr) return gt_thr[h - TH_BASE].state == 3;
    return 1; /* mutex/semaphore/process/unknown: always signaled */
}
static void gt_consume(uint32_t h) {
    if (h - EV_BASE < (uint32_t)gt_nev && !gt_ev[h - EV_BASE].manual) gt_ev[h - EV_BASE].signaled = 0;
}
static int gt_check_wait(int t, uint32_t *res) {
    uint32_t k, ready = 0;
    for (k = 0; k < gt_thr[t].wait_n; k++) {
        if (gt_is_signaled(gt_thr[t].wait_handles[k])) {
            if (!gt_thr[t].wait_all) {
                gt_consume(gt_thr[t].wait_handles[k]);
                *res = k; return 1;
            }
            ready++;
        }
    }
    if (gt_thr[t].wait_all && ready == gt_thr[t].wait_n) {
        for (k = 0; k < gt_thr[t].wait_n; k++) gt_consume(gt_thr[t].wait_handles[k]);
        *res = 0; return 1;
    }
    return 0;
}
static void gt_wake_all(void) {
    int i;
    for (i = 0; i < gt_nthr; i++) {
        uint32_t res = 0;
        if (gt_thr[i].used && gt_thr[i].state == 2 && gt_check_wait(i, &res)) {
            gt_thr[i].state = 1;
            gt_thr[i].cpu.g.r[0] = res;
            gt_thr[i].cpu.g.r[4] = gt_thr[i].wait_sp + gt_thr[i].wait_pop;
            gt_thr[i].cpu.eip = gt_thr[i].wait_ret;
        }
    }
}
static int gt_switch(int next) {
    if (next == gt_cur) return 0;
    gt_thr[gt_cur].cpu = cpu;
    memcpy(gt_thr[gt_cur].teb_head, mem + TEB, 0x40);
    gt_cur = next;
    memcpy(mem + TEB, gt_thr[gt_cur].teb_head, 0x40);
    cpu = gt_thr[gt_cur].cpu;
    return 1;
}
static int gt_yield(void) {
    int i, next = -1;
    gt_wake_all();
    for (i = 1; i <= gt_nthr; i++) {
        int c = (gt_cur + i) % gt_nthr;
        if (gt_thr[c].used && gt_thr[c].state == 1) { next = c; break; }
    }
    if (next < 0) die("green-thread deadlock (no runnable thread; cur=%d)", gt_cur);
    return gt_switch(next);
}
static uint32_t gt_spawn(uint32_t fn, uint32_t param, uint32_t *out_tid) {
    int t, s; uint32_t arr, stk;
    gt_init_main();
    if (gt_nthr >= MAX_GT) die("too many threads");
    t = gt_nthr++;
    memset(&gt_thr[t], 0, sizeof gt_thr[t]);
    gt_thr[t].used = 1; gt_thr[t].state = 1; gt_thr[t].tid = (uint32_t)(t + 1);
    gt_thr[t].hthread = TH_BASE + (uint32_t)t;
    stk = take(GT_STACK_SZ, 0x1000);
    if (!stk) die("out of stack for thread %d", t);
    gt_thr[t].stack_top = stk + GT_STACK_SZ - 16;
    arr = take(MAXMOD * 4, 4);
    for (s = 0; s < gt_tls_slots; s++) {
        uint32_t blk = take((gt_tls_mods[s].tot_sz ? gt_tls_mods[s].tot_sz + 15u : 16u) & ~15u, 16);
        if (gt_tls_mods[s].raw_sz) memcpy(mem + blk, mem + gt_tls_mods[s].raw_src, gt_tls_mods[s].raw_sz);
        w32(arr + 4u * (uint32_t)s, blk);
    }
    gt_thr[t].tls_arr = arr;
    memcpy(gt_thr[t].teb_head, mem + TEB, 0x40);
    { uint32_t bad = BAD, self = TEB, top = stk + GT_STACK_SZ, lim = stk;
      memcpy(gt_thr[t].teb_head + 0x00, &bad, 4);
      memcpy(gt_thr[t].teb_head + 0x04, &top, 4);
      memcpy(gt_thr[t].teb_head + 0x08, &lim, 4);
      memcpy(gt_thr[t].teb_head + 0x18, &self, 4);
      memcpy(gt_thr[t].teb_head + 0x2c, &arr, 4); }
    gt_thr[t].cpu.mem = mem;
    gt_thr[t].cpu.flags = 0x202;
    gt_thr[t].cpu.g.r[4] = gt_thr[t].stack_top;
    gt_thr[t].cpu.g.r[4] -= 4; w32(gt_thr[t].cpu.g.r[4], param);
    gt_thr[t].cpu.g.r[4] -= 4; w32(gt_thr[t].cpu.g.r[4], GT_TRAMP);
    gt_thr[t].cpu.eip = fn;
    if (out_tid) *out_tid = gt_thr[t].tid;
    return gt_thr[t].hthread;
}
static void gt_exit_cur(void) {
    gt_thr[gt_cur].state = 3;
    gt_wake_all();
    gt_yield();
}


static int me;                          /* the program this process runs; its DLLs are every module that is not an .EXE */
static int is_program(int i) { const char *e = strrchr(modules[i].file, '.'); return e && !strcmp(e, ".EXE"); }
static uint32_t m16(uint32_t a) { return r32(a) & 0xffff; }
static const char *base_name(const char *p) {
    const char *s = p;
    for (; *p; p++) if (*p == '\\' || *p == '/') s = p + 1;
    return s;
}
/* "C:\BIN\c1xx.dll", "c1xx" and "C1XX.DLL" all name BIN/C1XX.DLL */
static int find_module(const char *want) {
    int i; const char *w = base_name(want);
    for (i = 0; i < nmodules; i++) {
        const char *f = base_name(modules[i].file); size_t n = 0;
        if (!md[i].size) continue;                 /* another program of this build: not loaded */
        while (f[n] && w[n] && toupper((unsigned char)f[n]) == toupper((unsigned char)w[n])) n++;
        if (!w[n] && (!f[n] || (!strchr(w, '.') && f[n] == '.'))) return i;
    }
    return -1;
}
static int find_name(int i, const char *program) {          /* is BIN/C2.EXE the program "C2"? */
    const char *f = base_name(modules[i].file); size_t n = strlen(program);
    return !strncmp(f, program, n) && f[n] == '.';
}
static int module_at(uint32_t a) {
    int i;
    for (i = 0; i < nmodules; i++) if (a - md[i].base < md[i].size) return i;
    return -1;
}
static int module_of_handle(uint32_t h) {
    int i;
    if (!h) return me;
    for (i = 0; i < nmodules; i++) if (md[i].base == h) return i;
    return -1;
}

static void map_module(int i) {
    char path[700], rel[96]; FILE *f; long n; unsigned char *d; uint32_t h, pref, base = modules[i].base, delta, so, k;
    uint16_t nsec, optsz, chars; uint32_t hdrsize, reloc, relsize;
    snprintf(rel, sizeof rel, "C:\\%s", modules[i].file); host_path(rel, path, sizeof path);
    if (!(f = fopen(path, "rb"))) die("cannot open %s", path);
    fseek(f, 0, SEEK_END); n = ftell(f); fseek(f, 0, SEEK_SET);
    d = malloc((size_t)n);
    if (!d || fread(d, 1, (size_t)n, f) != (size_t)n) die("cannot read %s", path);
    fclose(f);
#define U32(o) ({ uint32_t v_; memcpy(&v_, d + (o), 4); v_; })
    h = U32(0x3c);
    memcpy(&nsec, d + h + 6, 2); memcpy(&optsz, d + h + 20, 2); memcpy(&chars, d + h + 22, 2);
    pref = U32(h + 24 + 28); md[i].size = U32(h + 24 + 56); md[i].base = base; md[i].dll = (chars & 0x2000) != 0;
    md[i].entry = U32(h + 24 + 16) ? base + U32(h + 24 + 16) : 0;
    hdrsize = U32(h + 24 + 60); if (hdrsize > (uint32_t)n) hdrsize = (uint32_t)n;
    if (base + md[i].size > STUB) die("%s does not fit the guest address space", path);
    memcpy(mem + base, d, hdrsize);
    so = h + 24 + optsz;
    for (k = 0; k < nsec; k++) {
        uint32_t vs = U32(so + 40 * k + 8), rva = U32(so + 40 * k + 12), rs = U32(so + 40 * k + 16), off = U32(so + 40 * k + 20), c;
        if (!off || !rs) continue;
        if (off + rs > (uint32_t)n || rva >= md[i].size) die("bad section %u in %s", (unsigned)k, path);
        c = vs && vs < rs ? vs : rs; if (c > md[i].size - rva) c = md[i].size - rva;
        memcpy(mem + base + rva, d + off, c);
    }
    md[i].expdir = U32(h + 24 + 96); md[i].expsize = U32(h + 24 + 96 + 4); md[i].rsrc = U32(h + 24 + 96 + 16);
    md[i].tls = U32(h + 24 + 96 + 72);
    reloc = U32(h + 24 + 96 + 40); relsize = U32(h + 24 + 96 + 44); delta = base - pref;
    if (delta) {
        uint32_t p = base + reloc, end = p + relsize;
        if (!reloc) {
            if (md[i].entry || md[i].expdir) die("%s cannot be moved", path);
        } else {
            while (p < end && r32(p + 4) >= 8) {
                uint32_t page = base + r32(p), bytes = r32(p + 4), e;
                for (e = 8; e + 2 <= bytes; e += 2) { uint32_t v = m16(p + e); if (v >> 12 == 3) w32(page + (v & 0xfff), r32(page + (v & 0xfff)) + delta); }
                p += bytes;
            }
        }
    }
    free(d);
#undef U32
}

/* address of an export by name, or by ordinal when name is NULL; 0 if absent */
static uint32_t export_of(int i, const char *name, uint32_t ordinal) {
    uint32_t b = md[i].base, e, nnames, k, idx = BAD, rva;
    if (!md[i].expdir) return 0;
    e = b + md[i].expdir; nnames = r32(e + 24);
    if (name) {
        for (k = 0; k < nnames; k++) if (!strcmp(str(b + r32(b + r32(e + 32) + 4 * k)), name)) { idx = m16(b + r32(e + 36) + 2 * k); break; }
    } else idx = ordinal - r32(e + 16);
    if (idx >= r32(e + 20)) return 0;
    rva = r32(b + r32(e + 28) + 4 * idx);
    if (rva - md[i].expdir < md[i].expsize) die("%s forwards an export, which is not supported", modules[i].file);
    return rva ? b + rva : 0;
}

static uint32_t stub_for(const char *name) {
    int k, i, pop = -1; char dec[64];
    for (i = 0; i < nhostfns; i++) if (!strcmp(hostfns[i].name, name)) pop = hostfns[i].pop;
    if (pop < 0) snprintf(dec, sizeof dec, "?%s", name);                 /* reported only if it is called */
    else snprintf(dec, sizeof dec, "_%s@%d", name, pop);
    for (k = 0; k < nstubs; k++) if (!strcmp(stubs[k], dec)) return STUB + 4 * (uint32_t)k;
    if (nstubs == MAXSTUB) die("too many imports");
    strcpy(stubs[nstubs], dec); return STUB + 4 * (uint32_t)nstubs++;
}

static void bind_module(int i) {
    uint32_t b = md[i].base, lfa = r32(b + 0x3c), p = r32(b + lfa + 24 + 96 + 8);
    if (!p) return;
    for (p += b; r32(p + 12) || r32(p + 16); p += 20) {
        const char *dll = str(b + r32(p + 12)); int from = find_module(dll);
        uint32_t ft = b + r32(p + 16), names = r32(p) ? b + r32(p) : ft, k;
        for (k = 0; r32(names + 4 * k); k++) {
            uint32_t v = r32(names + 4 * k), to; const char *nm = v >> 31 ? NULL : str(b + v + 2);
            if (from >= 0) {
                if (!(to = export_of(from, nm, v & 0xffff))) die("%s: %s has no export %s", modules[i].file, dll, nm ? nm : "(ordinal)");
            } else {
                if (!nm) { char t[48]; snprintf(t, sizeof t, "%.30s#%u", dll, (unsigned)(v & 0xffff)); to = stub_for(t); }
                else to = stub_for(nm);
            }
            w32(ft + 4 * k, to);
        }
    }
}

/* run DllMain(base, DLL_PROCESS_ATTACH, 0) before control reaches ret with val in EAX */
static void start_dll(int i, uint32_t ret, uint32_t val) {
    md[i].started = 1;
    if (npend == 64) die("DLL loading nested too deeply");
    pend[npend].ret = ret; pend[npend].val = val; npend++;
    push32(&cpu, 0); push32(&cpu, 1); push32(&cpu, md[i].base); push32(&cpu, TRAMP);
    cpu.eip = md[i].entry;
}
static void collect_deps(int i, int *vis, int *order, int *norder) {
    uint32_t b = md[i].base, lfa = r32(b + 0x3c), p = r32(b + lfa + 24 + 96 + 8);
    if (!p) return;
    for (p += b; r32(p + 12) || r32(p + 16); p += 20) {
        int m = find_module(str(b + r32(p + 12)));
        if (m < 0 || vis[m] || !md[m].dll || md[m].started) continue;
        vis[m] = 1;
        collect_deps(m, vis, order, norder);
        if (md[m].entry) order[(*norder)++] = m;
    }
}
static void start_dll_tree(int i, uint32_t ret, uint32_t val) {
    int vis[MAXMOD] = {0}, order[MAXMOD], norder = 0, k;
    vis[i] = 1;
    collect_deps(i, vis, order, &norder);
    if (md[i].dll && !md[i].started && md[i].entry) start_dll(i, ret, val);
    else { cpu.eip = ret; cpu.g.r[0] = val; }
    for (k = norder - 1; k >= 0; k--) start_dll(order[k], cpu.eip, 0);
}

/* The guest's memory: one first-fit allocator for the heap, VirtualAlloc and mapped views. These compilers free and
 * allocate far more than they hold at once (115 MB passed through HeapAlloc for one file of 60 templates), so freed
 * memory has to come back. The free blocks are kept here, sorted by address. */
typedef struct { uint32_t at, len; } Span;
static Span *spans; static int nspans, capspans;
static struct { uint32_t at, len; } regions[256];               /* VirtualAlloc reservations */

static void span_insert(int i, uint32_t at, uint32_t len) {
    if (nspans == capspans) { capspans = capspans ? capspans * 2 : 1024; spans = realloc(spans, (size_t)capspans * sizeof *spans); if (!spans) die("out of memory"); }
    memmove(spans + i + 1, spans + i, (size_t)(nspans - i) * sizeof *spans); spans[i].at = at; spans[i].len = len; nspans++;
}
static void span_drop(int i) { memmove(spans + i, spans + i + 1, (size_t)(--nspans - i) * sizeof *spans); }
/* A 32-bit host cannot hold 2 GB, so such a build has a small space and ILK_WINDOW: the 64 MB from 0x43ff0000, where
 * LINK maps its .ilk, are the same bytes as that address masked. The lifted code masks every address already. The
 * heap stays out of those bytes and this map says which pages of the window are in use. LINK 7.10 maps at 0x4fff0000 and
 * reserves 256 MB there (ILK_WINDOW_7): that much can be reserved, and only its first 64 MB can hold a file. */
#define AT(a) (mem + ((a) & MASK))
#ifdef ILK_WINDOW
#ifdef ILK_WINDOW_7
#define WINDOW_LEN 0x10000000u
#else
#define WINDOW_LEN 0x04000000u
#endif
static uint8_t window[WINDOW_LEN >> 12];
static int window_take(uint32_t at, uint32_t len) {
    uint32_t p, first = (at - WINDOW) >> 12, n = (len + 0xfffu) >> 12;
    if (len > WINDOW_LEN - (at - WINDOW)) return 0;
    for (p = first; p < first + n; p++) if (window[p]) return 0;
    memset(window + first, 1, n); return 1;
}
#endif
static void span_cut(uint32_t lo, uint32_t hi) {                 /* takes a range out of the free space */
    int k;
    for (k = 0; k < nspans; k++) {
        uint32_t at = spans[k].at, end = at + spans[k].len;
        if (hi <= at || lo >= end) continue;
        if (lo > at) { spans[k].len = lo - at; if (hi < end) span_insert(k + 1, hi, end - hi); }
        else if (hi < end) { spans[k].at = hi; spans[k].len = end - hi; }
        else span_drop(k--);
    }
}
static uint32_t take(uint32_t len, uint32_t align) {             /* zeroed; 0 when the address space is full */
    int i;
    if (!spans) {                                               /* the free space, around any module loaded inside it */
        int m;
        span_insert(0, HEAP, SPACE_END - HEAP);
        for (m = 0; m < nmodules; m++) if (md[m].size) span_cut(md[m].base, (md[m].base + md[m].size + 0xffffu) & ~0xffffu);
#ifdef ILK_WINDOW
        span_cut(WINDOW & MASK, (WINDOW & MASK) + WINDOW_BACKED);
#endif
    }
    for (i = 0; i < nspans; i++) {
        uint32_t at = (spans[i].at + align - 1) & ~(align - 1), skip = at - spans[i].at, rest;
        if (spans[i].len < skip || spans[i].len - skip < len) continue;
        rest = spans[i].len - skip - len;
        if (skip) { spans[i].len = skip; if (rest) span_insert(i + 1, at + len, rest); }
        else if (rest) { spans[i].at = at + len; spans[i].len = rest; }
        else span_drop(i);
        memset(mem + at, 0, len); return at;
    }
    return 0;
}
static void give(uint32_t at, uint32_t len) {
    int lo = 0, hi = nspans;
#ifdef ILK_WINDOW
    if (at - WINDOW < WINDOW_LEN) { memset(window + ((at - WINDOW) >> 12), 0, (len + 0xfffu) >> 12); return; }
#endif
    while (lo < hi) { int mid = (lo + hi) / 2; if (spans[mid].at < at) lo = mid + 1; else hi = mid; }
    span_insert(lo, at, len);
    if (lo + 1 < nspans && spans[lo].at + spans[lo].len == spans[lo + 1].at) { spans[lo].len += spans[lo + 1].len; span_drop(lo + 1); }
    if (lo && spans[lo - 1].at + spans[lo - 1].len == spans[lo].at) { spans[lo - 1].len += spans[lo].len; span_drop(lo); }
}
/* a heap block has its requested size at p-8 and the length taken at p-4 */
static uint32_t heap_alloc(uint32_t size) {
    uint32_t len, at;
    if (size > 0x0f000000u) return fail(8, 0);
    len = (size + 8 + 15) & ~15u;
    if (!(at = take(len, 8))) return fail(8, 0);
    w32(at, size); w32(at + 4, len); return at + 8;
}
static void heap_free(uint32_t p) {
    uint32_t len;
    if (!p) return;
    len = r32(p - 4); if (!len) return;                       /* freed already */
    w32(p - 4, 0); give(p - 8, len);
}
/* A given range of the address space, if all of it is free: LINK maps its .ilk at a chosen address, then reserves the
 * rest of the 64 MB behind it so that the mapping can grow. Wine has something at 0x40000000, so there LINK's first
 * choice (0x3fff0000) is refused and it takes 0x43ff0000; the .ilk records the address, so the same is refused here
 * (docs/quirks.md). */
static int take_at(uint32_t at, uint32_t len) {
    int i;
    if (at < 0x40010000u && at + len > 0x40000000u) return 0;
    if (!spans) take(0x1000, 0x1000);                          /* builds the free list */
#ifdef ILK_WINDOW
    if (at - WINDOW < WINDOW_LEN) { if (!window_take(at, len)) return 0; if (at - WINDOW < WINDOW_BACKED) memset(AT(at), 0, len < WINDOW + WINDOW_BACKED - at ? len : WINDOW + WINDOW_BACKED - at); return 1; }
#endif
    for (i = 0; i < nspans; i++) {
        uint32_t lo = spans[i].at, end = lo + spans[i].len;
        if (at < lo || at >= end || len > end - at) continue;
        if (at > lo) { spans[i].len = at - lo; if (at + len < end) span_insert(i + 1, at + len, end - at - len); }
        else if (at + len < end) { spans[i].at = at + len; spans[i].len = end - at - len; }
        else span_drop(i);
        memset(mem + at, 0, len);
        return 1;
    }
    return 0;
}
/* MEM_TOP_DOWN: the highest free place. Visual C++ 7.1 reserves its main heap so, and orders some functions by address. */
static uint32_t take_top(uint32_t len) {
    int i;
    if (!spans) take(0x1000, 0x1000);
    for (i = nspans - 1; i >= 0; i--) {
        uint32_t lo = spans[i].at, end = lo + spans[i].len, at;
        if (spans[i].len < len) continue;
        at = (end - len) & ~0xffffu;
        if (at >= lo && take_at(at, len)) return at;
    }
    return 0;
}
static uint32_t virtual_alloc(uint32_t want, uint32_t size, uint32_t how) {
    uint32_t len = (size + 0xfffu) & ~0xfffu, at; int k;
    if (want && !(how & 0x2000u)) return want;                /* committing part of a reservation, zeroed already */
    for (k = 0; k < 256 && regions[k].len; k++) ;
    if (k == 256) die("too many VirtualAlloc regions");
    if (!want) { if (!(at = how & 0x100000u ? take_top(len) : take(len, 0x10000))) return fail(8, 0); }   /* Windows reserves on 64 KB boundaries */
    else if (take_at(at = want, len)) ;
    else return fail(487, 0);
    regions[k].at = at; regions[k].len = len; return at;
}
static uint32_t virtual_free(uint32_t at, uint32_t size, uint32_t how) {
    int k;
    if (how & 0x4000u) { if (size && (at & MASK) < STUB) memset(AT(at), 0, size); return 1; }   /* decommit: zero when used again */
    for (k = 0; k < 256; k++) if (regions[k].len && regions[k].at == at) { give(at, regions[k].len); regions[k].len = 0; return 1; }
    return fail(487, 0);
}

/* File mappings (the Processor Pack's code generator and the front ends use them): a view is a copy of the file in
 * guest memory, written back when it is unmapped. Handles are MAPH + slot, apart from the file handles. */
#define MAPH 0x00600000u
static struct { int used, fd; uint32_t size; } maps[64];
static struct { uint32_t at, cap, len, off; int map, write, fd, chosen; } views[128];

static uint32_t map_create(const uint32_t *a) {
    int k, fd = a[0] == BAD ? -1 : fd_of(a[0]); struct stat st; uint32_t size = a[4];
    if (a[0] != BAD && (fd < 0 || fstat(fd, &st))) return fail(6, 0);
    if (!size && fd >= 0) size = (uint32_t)st.st_size;
    if (!size) return fail(1006, 0);
    for (k = 0; k < 64 && maps[k].used; k++) ;
    if (k == 64) die("too many file mappings");
    maps[k].used = 1; maps[k].fd = fd < 0 ? -1 : dup(fd); maps[k].size = size;
    if (fd >= 0 && (uint32_t)st.st_size < size) {               /* CreateFileMapping grows the file */
#ifdef _WIN32
        _chsize(fd, (long)size);
#else
        if (ftruncate(fd, size)) return fail(112, 0);
#endif
    }
    lasterr = 0; return MAPH + (uint32_t)k;
}
static uint32_t map_view(const uint32_t *a) {                   /* (mapping, access, offset high, offset low, length) */
    uint32_t k = a[0] - MAPH, off = a[3], len = a[4], cap; int v;
    if (k >= 64 || !maps[k].used || off >= maps[k].size) return fail(6, 0);
    if (!len || len > maps[k].size - off) len = maps[k].size - off;
    cap = (len + 0xffff) & ~0xffffu;
    if (getenv("MSC7_TRACE") && a[5]) fprintf(stderr, "view at %08x length %x\n", a[5], cap);
    if (a[5]) {                                                 /* a view at a chosen address */
        for (v = 0; v < 128 && !(views[v].map == 0 && views[v].at == a[5] && views[v].cap >= cap); v++) ;
        if (v == 128) {
            for (v = 0; v < 128 && views[v].cap; v++) ;
            if (v == 128) die("too many mapped views");
#ifdef ILK_WINDOW
            if (a[5] - WINDOW < WINDOW_LEN && cap > WINDOW_BACKED - (a[5] - WINDOW)) return fail(487, 0);
#endif
            if ((a[5] & 0xffff) || !take_at(a[5], cap)) return fail(487, 0);
            views[v].at = a[5]; views[v].cap = cap; views[v].chosen = 1;
        }
    } else {
    for (v = 0; v < 128 && !(views[v].map == 0 && views[v].cap >= cap); v++) ;
    if (v == 128) {
        for (v = 0; v < 128 && views[v].cap; v++) ;
        if (v == 128) die("too many mapped views");
        if (!(views[v].at = take(cap, 0x10000))) return fail(8, 0);
        views[v].cap = cap;
    }
    }
    views[v].fd = maps[k].fd < 0 ? -1 : dup(maps[k].fd);       /* a view outlives its mapping's handle */
    views[v].map = (int)k + 1; views[v].len = len; views[v].off = off; views[v].write = (a[1] & 2) != 0;
    memset(AT(views[v].at), 0, views[v].cap);
    if (maps[k].fd >= 0 && (lseek(maps[k].fd, off, SEEK_SET) < 0 || read(maps[k].fd, AT(views[v].at), len) < 0)) return fail(5, 0);
    return views[v].at;
}
static uint32_t unmap_view(uint32_t at) {
    int v;
    for (v = 0; v < 128; v++) if (views[v].map && views[v].at == at) {
        int fd = views[v].fd;
        if (fd >= 0 && views[v].write && (lseek(fd, views[v].off, SEEK_SET) < 0 || write(fd, AT(at), views[v].len) < 0)) return fail(5, 0);
        if (fd >= 0) close(fd);
        views[v].map = 0;
        if (views[v].chosen) { give(at, views[v].cap); views[v].cap = 0; views[v].chosen = 0; }   /* LINK maps a grown .ilk at the same place */
        return 1;
    }
    return fail(487, 0);
}

/* a program that exits with views still mapped has its writes kept, as Windows would */
static void unmap_all(void) { int v; for (v = 0; v < 128; v++) if (views[v].map) unmap_view(views[v].at); }

/* CL hands flags to the passes it starts through the environment, so changes to it have to stick. */
static void set_env(const char *name, const char *value) {
    static char out[0x10000]; const char *e = str(ENVA); size_t n = 0, len = strlen(name), k;
    for (; *e; e += strlen(e) + 1) {
        for (k = 0; k < len && toupper((unsigned char)e[k]) == toupper((unsigned char)name[k]); k++) ;
        if (k == len && e[len] == '=') continue;
        if (n + strlen(e) + 2 >= sizeof out) die("environment too large");
        strcpy(out + n, e); n += strlen(e) + 1;
    }
    if (value) {
        if (n + len + strlen(value) + 3 >= sizeof out) die("environment too large");
        n += (size_t)sprintf(out + n, "%s=%s", name, value) + 1;
    }
    out[n++] = 0; memcpy(mem + ENVA, out, n);
}

/* "{xxxxxxxx-xxxx-xxxx-xxxx-xxxxxxxxxxxx}" in UTF-16 to a GUID; the C++ front end loads ole32 for this when it
 * meets __declspec(uuid), which <windows.h> does in C++. */
static uint32_t clsid_from_string(uint32_t text, uint32_t out) {
    static const int order[16] = {3, 2, 1, 0, 5, 4, 7, 6, 8, 9, 10, 11, 12, 13, 14, 15};
    int i, k = 1, d[2], j;
    if (!text) { memset(mem + out, 0, 16); return 0; }
    if (m16(text) != '{') return 0x800401f3u;                  /* CO_E_CLASSSTRING */
    for (i = 0; i < 16; i++) {
        if (i == 4 || i == 6 || i == 8 || i == 10) { if (m16(text + 2 * (uint32_t)k++) != '-') return 0x800401f3u; }
        for (j = 0; j < 2; j++) {
            int c = (int)m16(text + 2 * (uint32_t)k++);
            if (c > 127 || !isxdigit(c)) return 0x800401f3u;
            d[j] = isdigit(c) ? c - '0' : tolower(c) - 'a' + 10;
        }
        mem[(out + (uint32_t)order[i]) & MASK] = (uint8_t)(d[0] * 16 + d[1]);
    }
    if (m16(text + 2 * (uint32_t)k) != '}' || m16(text + 2 * (uint32_t)k + 2)) return 0x800401f3u;
    return 0;
}

/* The file calls only the linker and MSPDB make. Temporary files go in the current directory. */
static uint32_t copy_file(const char *from, const char *to, uint32_t keep) {
    char src[600], dst[600], buf[65536]; FILE *in, *out; size_t n; int ok = 1;
    host_path(from, src, sizeof src); host_path(to, dst, sizeof dst);
    if (keep && (out = fopen(dst, "rb"))) { fclose(out); return fail(80, 0); }
    if (!(in = fopen(src, "rb"))) return fail(2, 0);
    if (!(out = fopen(dst, "wb"))) { fclose(in); return fail(5, 0); }
    while ((n = fread(buf, 1, sizeof buf, in))) if (fwrite(buf, 1, n, out) != n) ok = 0;
    if (ferror(in)) ok = 0;
    fclose(in); if (fclose(out)) ok = 0;
    return ok ? 1 : fail(112, 0);
}
static uint32_t temp_file_name(uint32_t dir, uint32_t prefix, uint32_t unique, uint32_t out) {
    char name[300], host[600]; const char *d = str(dir); size_t n = strlen(d); uint32_t k = unique ? unique : 0x1000; int fd;     /* four digits, as Windows gives nearly always: LINK 7.10 stores the name */
    for (;;) {
        snprintf(name, sizeof name, "%.200s%s%.3s%x.tmp", d, n && d[n - 1] != '\\' && d[n - 1] != '/' ? "\\" : "", prefix ? str(prefix) : "", (unsigned)(k & 0xffff));
        if (unique) break;
        host_path(name, host, sizeof host);
        /* O_EXCL makes the check and the creation one step: two compiles in one directory never get the same name. */
        fd = open(host, O_WRONLY | O_CREAT | O_EXCL | O_BINARY, 0644);
        if (fd < 0) { if (errno == EEXIST) { if (++k > 0xffff) return fail(80, 0); continue; } return fail(5, 0); }
        close(fd); break;
    }
    strcpy(str(out), name); return k;
}
static uint32_t search_path(const uint32_t *a) {              /* (path, name, extension, size, buffer, file part) */
    char name[600], host[600]; const char *base = str(a[1]); FILE *f; size_t n;
    snprintf(name, sizeof name, "%s%s", base, a[2] && !strchr(base, '.') ? str(a[2]) : "");
    host_path(name, host, sizeof host);
    if (!(f = fopen(host, "rb"))) return fail(2, 0);
    fclose(f); n = strlen(name);
    if (n + 1 > a[3]) return (uint32_t)n + 1;
    memcpy(str(a[4]), name, n + 1);
    if (a[5]) { size_t k = n; while (k && name[k - 1] != '\\' && name[k - 1] != '/') k--; w32(a[5], a[4] + (uint32_t)k); }
    return (uint32_t)n;
}

/* USER32's wsprintfA, which RCDLL formats with: %[flags][width][.precision][h|l]c, d, i, u, x, X, s and %%. The
 * arguments follow the format on the guest stack. */
static uint32_t wsprintf_a(uint32_t out, uint32_t fmt, uint32_t args) {
    const char *f = str(fmt); char *o = str(out); size_t n = 0;
    while (*f && n < 1023) {
        char spec[24], piece[1100]; size_t k = 0; int wide = 0;
        if (*f != '%') { o[n++] = *f++; continue; }
        spec[k++] = *f++;
        while (*f && strchr("-#0123456789.", *f) && k < 16) spec[k++] = *f++;
        while (*f == 'l' || *f == 'h' || *f == 'w') wide |= *f++ != 'h';
        if (!*f) break;
        spec[k++] = *f; spec[k] = 0;
        if (*f == '%') snprintf(piece, sizeof piece, "%%");
        else if (*f == 's' && wide) {                         /* %ws, %ls: UTF-16, the low bytes */
            uint32_t p = r32(args); char t[512]; size_t j = 0; args += 4;
            while (p && j < 511 && m16(p + 2 * (uint32_t)j)) { t[j] = (char)m16(p + 2 * (uint32_t)j); j++; }
            t[j] = 0; snprintf(piece, sizeof piece, spec, p ? t : "(null)");
        }
        else if (*f == 's') { uint32_t p = r32(args); args += 4; snprintf(piece, sizeof piece, spec, p ? str(p) : "(null)"); }
        else if (strchr("cdiuxX", *f)) { snprintf(piece, sizeof piece, spec, (int)r32(args)); args += 4; }
        else die("wsprintf: unsupported format %s", spec);
        f++;
        for (k = 0; piece[k] && n < 1023; k++) o[n++] = piece[k];
    }
    o[n] = 0; return (uint32_t)n;
}

/* FormatMessageA from a module's message table, which RC takes its banner and progress lines from. Handles %n, %0,
 * %% and the inserts %1 to %99 with an optional !printf format! of s or a number. */
static uint32_t format_message(const uint32_t *a) {             /* flags, source, id, language, buffer, size, arguments */
    uint32_t flags = a[0], base, dir, k, count, text = 0, out, cap; int i = -1, m, level, wide = 0; char *o; size_t n = 0, end = 0;
    for (m = 0; m < nmodules; m++) if (md[m].size && md[m].base == a[1]) i = m;
    if (flags & 0x400) { text = a[1]; end = strlen(str(a[1])); }    /* FROM_STRING */
    else {
    if (!(flags & 0x800) || i < 0 || !md[i].rsrc) return fail(317, 0);      /* ERROR_MR_MID_NOT_FOUND */
    base = md[i].base + md[i].rsrc; dir = base;
    for (level = 0; level < 3; level++) {                       /* type 11 (message table), first name, first language */
        uint32_t cnt = (uint32_t)m16(dir + 12) + m16(dir + 14), found = 0;
        for (k = 0; k < cnt; k++) {
            uint32_t id = r32(dir + 16 + 8 * k), to = r32(dir + 20 + 8 * k);
            if (level == 0 && id != 11) continue;
            dir = base + (to & 0x7fffffffu); found = 1; break;
        }
        if (!found) return fail(317, 0);
    }
    dir = md[i].base + r32(dir);                                /* the data entry gives an RVA */
    count = r32(dir);
    for (k = 0; k < count && !text; k++) {
        uint32_t lo = r32(dir + 4 + 12 * k), hi = r32(dir + 8 + 12 * k), at = dir + r32(dir + 12 + 12 * k), id;
        if (a[2] < lo || a[2] > hi) continue;
        for (id = lo; id < a[2]; id++) at += m16(at);
        wide = m16(at + 2) & 1; text = at + 4; end = m16(at) - 4u;
    }
    }
    if (!text) return fail(317, 0);
    if (flags & 0x100) { cap = 4096; if (!(out = heap_alloc(cap))) return 0; w32(a[4], out); }     /* ALLOCATE_BUFFER */
    else { out = a[4]; cap = a[5]; }
    if (!cap) return fail(122, 0);
    o = str(out);
#define CH(at) (wide ? (int)m16(text + 2 * (uint32_t)(at)) : mem[(text + (uint32_t)(at)) & MASK])
#define PUT(c) do { if (n + 1 < cap) o[n++] = (char)(c); } while (0)
    if (wide) end /= 2;
    for (k = 0; k < end && CH(k); k++) {
        int c = CH(k), d;
        if (c != '%' || (flags & 0x200)) { PUT(c); continue; }   /* IGNORE_INSERTS */
        d = CH(k + 1); k++;
        if (d == '0') break;
        if (d == 'n') { PUT('\r'); PUT('\n'); }
        else if (d >= '1' && d <= '9') {
            int num = d - '0', numeric = 0, wstr = 0; uint32_t list, v;
            if (isdigit(CH(k + 1))) num = num * 10 + CH(++k) - '0';
            if (CH(k + 1) == '!') { for (k += 2; CH(k) && CH(k) != '!'; k++) { if (strchr("diuxX", CH(k))) numeric = 1; if (CH(k) == 'w' || CH(k) == 'l' || CH(k) == 'S') wstr = 1; } }
            if (!a[6]) continue;
            list = flags & 0x2000 ? a[6] : r32(a[6]);           /* ARGUMENT_ARRAY, else a va_list pointer */
            v = r32(list + 4 * (uint32_t)(num - 1));
            if (numeric) { char t[16]; int j; snprintf(t, sizeof t, "%d", (int)v); for (j = 0; t[j]; j++) PUT(t[j]); }
            else if (wstr) { for (; m16(v); v += 2) PUT(m16(v)); }
            else { const char *t = str(v); while (*t) PUT(*t++); }
        } else PUT(d);
    }
    o[n] = 0; return (uint32_t)n;
#undef CH
#undef PUT
}

/* CT_CTYPE1 of a byte of code page 1252, as GetStringTypeA reports it: LINK /dump prints accented letters as text */
static uint16_t ctype_1252(int ch) {
    if (ch == 9) return 0x68;
    if (ch < 128 && isalpha(ch) && isxdigit(ch)) return isupper(ch) ? 0x181 : 0x182;
    if (ch == 0x88) return 0x100;                               /* a letter to the run-time: VC5 keeps it in symbol names */
    if (ch == 0xaa || ch == 0xb5 || ch == 0xba) return 0x112;
    if (ch == 0xad) return 0x30;
    if (ch < 128) return (uint16_t)(isupper(ch) ? 0x101 : islower(ch) ? 0x102 : isdigit(ch) ? 0x84 : ch == ' ' ? 0x48 :
                                    isspace(ch) ? 0x28 : iscntrl(ch) ? 0x20 : ispunct(ch) ? 0x10 : 0);
    if (ch == 0x81 || ch == 0x8d || ch == 0x8f || ch == 0x90 || ch == 0x9d) return 0x20;
    if (ch == 0x8a || ch == 0x8c || ch == 0x8e || ch == 0x9f || (ch >= 0xc0 && ch <= 0xde && ch != 0xd7)) return 0x101;
    if (ch == 0x83 || ch == 0x9a || ch == 0x9c || ch == 0x9e || ch == 0xaa || ch == 0xb5 || ch == 0xba || (ch >= 0xdf && ch != 0xf7)) return 0x102;
    if (ch == 0xa0) return 0x48;
    if (ch == 0x80 || ch == 0x98 || ch == 0x99) return 0;      /* not printable to the original run-time */
    if (ch == 0xb2 || ch == 0xb3 || ch == 0xb9) return 0x14;
    return 0x10;
}

static uint32_t wlen(uint32_t p) { uint32_t n = 0; while (p && m16(p + 2 * n)) n++; return n; }
static void widen_to(uint32_t dst, const char *s, uint32_t cap) {
    uint32_t j = 0;
    if (!cap) return;
    while (s[j] && j + 1 < cap) { w16(dst + 2 * j, (uint8_t)s[j]); j++; }
    w16(dst + 2 * j, 0);
}
static void narrow_to(uint32_t src, char *dst, size_t cap) {
    size_t j = 0;
    while (src && j + 1 < cap && m16(src + 2 * (uint32_t)j)) { dst[j] = (char)m16(src + 2 * (uint32_t)j); j++; }
    dst[j] = 0;
}
/* FindResource: the data entry of (type, name) in a module, in whichever language comes first. Names and types are numbers
 * or text; only numbers and plain text names are looked up. */
static uint32_t find_resource(int m, uint32_t name, uint32_t type, int wide) {
    uint32_t root = md[m].base + md[m].rsrc, dir = root, want[2], level, k;
    if (m < 0 || !md[m].rsrc) return fail(1812, 0);
    want[0] = type; want[1] = name;
    for (level = 0; level < 3; level++) {
        uint32_t cnt = (uint32_t)m16(dir + 12) + m16(dir + 14), to = 0;
        for (k = 0; k < cnt && !to; k++) {
            uint32_t id = r32(dir + 16 + 8 * k), off = r32(dir + 20 + 8 * k);
            if (level == 2) to = off;
            else if (want[level] >> 16 == 0) { if (id == want[level]) to = off; }
            else if (id >> 31) {
                uint32_t t = root + (id & 0x7fffffffu), n = m16(t), j;
                for (j = 0; j < n; j++) {
                    int c = wide ? (int)m16(want[level] + 2 * j) : mem[(want[level] + j) & MASK];
                    if (toupper(c) != toupper((int)m16(t + 2 + 2 * j))) break;
                }
                if (j == n && !(wide ? (int)m16(want[level] + 2 * n) : mem[(want[level] + n) & MASK])) to = off;
            }
        }
        if (!to) return fail(level ? 1814 : 1813, 0);
        dir = root + (to & 0x7fffffffu);
    }
    return dir;
}
static uint32_t load_string_w(int i, uint32_t id, uint32_t out, uint32_t max) {
    uint32_t entry, p, k, n;
    if (!(entry = find_resource(i, id / 16 + 1, 6, 1))) return 0;
    p = md[i].base + r32(entry);
    for (k = 0; k < id % 16; k++) p += 2 + 2 * m16(p);
    n = m16(p);
    if (!max) return 0;
    if (n >= max) n = max - 1;
    for (k = 0; k < n; k++) w16(out + 2 * k, m16(p + 2 + 2 * k));
    w16(out + 2 * n, 0); return n;
}
static uint32_t format_message_w(const uint32_t *a) {
    uint32_t flags = a[0], base, dir, k, count, text = 0, out, cap; int i = -1, m, level, wide = 1; size_t n = 0, end = 0;
    for (m = 0; m < nmodules; m++) if (md[m].size && md[m].base == a[1]) i = m;
    if (flags & 0x400) { text = a[1]; end = wlen(a[1]); }
    else {
        if (!(flags & 0x800) || i < 0 || !md[i].rsrc) return fail(317, 0);
        base = md[i].base + md[i].rsrc; dir = base;
        for (level = 0; level < 3; level++) {
            uint32_t cnt = (uint32_t)m16(dir + 12) + m16(dir + 14), found = 0;
            for (k = 0; k < cnt; k++) {
                uint32_t id = r32(dir + 16 + 8 * k), to = r32(dir + 20 + 8 * k);
                if (level == 0 && id != 11) continue;
                dir = base + (to & 0x7fffffffu); found = 1; break;
            }
            if (!found) return fail(317, 0);
        }
        dir = md[i].base + r32(dir); count = r32(dir);
        for (k = 0; k < count && !text; k++) {
            uint32_t lo = r32(dir + 4 + 12 * k), hi = r32(dir + 8 + 12 * k), at = dir + r32(dir + 12 + 12 * k), id;
            if (a[2] < lo || a[2] > hi) continue;
            for (id = lo; id < a[2]; id++) at += m16(at);
            wide = m16(at + 2) & 1; text = at + 4; end = (m16(at) - 4u) / (wide ? 2u : 1u);
        }
    }
    if (!text) return fail(317, 0);
    if (flags & 0x100) { cap = 4096; if (!(out = heap_alloc(cap * 2))) return 0; w32(a[4], out); }
    else { out = a[4]; cap = a[5]; }
    if (!cap) return fail(122, 0);
#define CHW(at) (wide ? (int)m16(text + 2 * (uint32_t)(at)) : mem[(text + (uint32_t)(at)) & MASK])
#define PUTW(c) do { if (n + 1 < cap) w16(out + 2 * (uint32_t)n++, (uint16_t)(c)); } while (0)
    for (k = 0; k < end && CHW(k); k++) {
        int c = CHW(k), d;
        if (c != '%' || (flags & 0x200)) { PUTW(c); continue; }
        d = CHW(k + 1); k++;
        if (d == '0') break;
        if (d == 'n') { PUTW('\r'); PUTW('\n'); }
        else if (d >= '1' && d <= '9') {
            int num = d - '0', numeric = 0, narrow_ins = 0; uint32_t list, v;
            if (isdigit(CHW(k + 1))) num = num * 10 + CHW(++k) - '0';
            if (CHW(k + 1) == '!') { for (k += 2; CHW(k) && CHW(k) != '!'; k++) { if (strchr("diuxX", CHW(k))) numeric = 1; if (CHW(k) == 'h' || CHW(k) == 'S') narrow_ins = 1; } }
            if (!a[6]) continue;
            list = flags & 0x2000 ? a[6] : r32(a[6]);
            v = r32(list + 4 * (uint32_t)(num - 1));
            if (numeric) { char t[16]; int j; snprintf(t, sizeof t, "%d", (int)v); for (j = 0; t[j]; j++) PUTW(t[j]); }
            else if (narrow_ins) { const char *t = str(v); while (*t) PUTW((uint8_t)*t++); }
            else { for (; m16(v); v += 2) PUTW(m16(v)); }
        } else PUTW(d);
    }
    w16(out + 2 * (uint32_t)n, 0); return (uint32_t)n;
#undef CHW
#undef PUTW
}
static uint32_t get_env_var(const char *name, char *out, size_t cap) {
    const char *e = str(ENVA); size_t n = strlen(name);
    for (; *e; e += strlen(e) + 1) {
        const char *v = e + n + 1; size_t j = 0;
        while (j < n && e[j] && toupper((unsigned char)e[j]) == toupper((unsigned char)name[j])) j++;
        if (j != n || e[n] != '=') continue;
        if (strlen(v) >= cap) return (uint32_t)strlen(v) + 1;
        strcpy(out, v); return (uint32_t)strlen(v);
    }
    return fail(203, 0);
}
static uint32_t expand_env(const char *src, char *dst, size_t cap) {
    size_t n = 0;
    while (*src) {
        if (*src == '%') {
            const char *end = strchr(src + 1, '%');
            if (end && end > src + 1 && (size_t)(end - src - 1) < 128) {
                char var[128], val[1024]; size_t vn = (size_t)(end - src - 1);
                memcpy(var, src + 1, vn); var[vn] = 0;
                lasterr = 0;
                if (get_env_var(var, val, sizeof val) && lasterr == 0) {
                    size_t vl = strlen(val);
                    if (n + vl < cap) memcpy(dst + n, val, vl);
                    n += vl; src = end + 1; continue;
                }
                lasterr = 0;
            }
        }
        if (n + 1 < cap) dst[n] = *src;
        n++; src++;
    }
    if (cap) dst[n < cap ? n : cap - 1] = 0;
    return (uint32_t)n + 1;
}
static void fill_find_data_w(uint32_t out, uint32_t out_a) {
    uint32_t j;
    memcpy(mem + (out & MASK), mem + (out_a & MASK), 44);
    for (j = 0; j < 260; j++) {
        uint8_t ch = mem[(out_a + 44 + j) & MASK];
        w16(out + 44 + 2 * j, ch);
        if (!ch) break;
    }
    w16(out + 44 + 2 * 259, 0);
}
static uint64_t qpc_counter = 1000000ull;

/* What Visual C++ 5 and 6 and their C run-time ask for beyond what the single-image passes did (or ask for
 * differently: they are told they run on Windows NT). 0 when the name is left to api(). */
static uint32_t wide_out(const char *s, uint32_t out, uint32_t cap) {   /* what the W path functions return */
    uint32_t k, n = (uint32_t)strlen(s);
    if (n + 1 > cap) return n + 1;
    for (k = 0; k <= n; k++) w16(out + 2 * k, (uint8_t)s[k]);
    return n;
}
static int runtime_api(const char *name, const uint32_t *a, uint32_t *eax) {
    int j, n;
#define IS(s) (!strncmp(name, "_" s "@", sizeof s + 1))
    {   /* W calls that only take a file name: the 8-bit call, with the name narrowed below the stack */
        static const char *const w[][2] = {{"_CreateFileW@28", "_CreateFileA@28"}, {"_GetFileAttributesW@4", "_GetFileAttributesA@4"},
            {"_SetFileAttributesW@8", "_SetFileAttributesA@8"}, {"_DeleteFileW@4", "_DeleteFileA@4"}, {"_GetDriveTypeW@4", "_GetDriveTypeA@4"},
            {"_CreateFileMappingW@24", "_CreateFileMappingA@24"}};
        for (j = 0; j < (int)(sizeof w / sizeof *w); j++) if (!strcmp(name, w[j][0])) {
            uint32_t sp = cpu.g.r[4], t = sp - 0x3000u, b[10]; int named = strncmp(name, "_CreateFileM", 12) != 0;
            if (named && a[0]) { snprintf(str(t), 1000, "%s", narrow(a[0])); w32(sp + 4, t); }
            memcpy(b, a, sizeof b); if (named && a[0]) b[0] = t;
            if (!runtime_api(w[j][1], b, eax)) *eax = api(w[j][1], sp);
            return 1;
        }
    }
    if (IS("GetFileAttributesExA")) {                           /* (name, level, attributes, three times, size) */
        char path[700]; struct stat st; int k;
        host_path(str(a[0]), path, sizeof path);
        if (stat(path, &st)) { *eax = fail(2, 0); return 1; }
        w32(a[2], S_ISDIR(st.st_mode) ? 0x10 : 0x20);
        for (k = 0; k < 3; k++) file_time(a[2] + 4 + 8 * (uint32_t)k, &st, path, -1);
        w32(a[2] + 28, (uint32_t)((uint64_t)st.st_size >> 32)); w32(a[2] + 32, (uint32_t)st.st_size); *eax = 1; return 1;
    }
    if (IS("GetLongPathNameW") || IS("GetShortPathNameW")) {    /* the name as it is on the disk, each part in its own case (none is shortened) */
        char want[700], path[700]; struct stat st; char *w, *p;
        snprintf(want, sizeof want, "%s", narrow(a[0])); host_path(want, path, sizeof path);
        if (stat(path, &st)) { *eax = fail(2, 0); return 1; }
        w = want + strlen(want); p = path + strlen(path);
        if (w > want + 3 && (w[-1] == '\\' || w[-1] == '/')) w--;                            /* a folder named with its separator */
        while (w > want && p > path && w[-1] != ':' && toupper((unsigned char)w[-1] == '/' ? '\\' : (unsigned char)w[-1]) == toupper(p[-1] == '/' ? '\\' : (unsigned char)p[-1])) {
            --w; --p; if (*p != '/') *w = *p;
        }
        *eax = wide_out(want, a[1], a[2]); return 1;
    }
    if (IS("GetFullPathNameW") || IS("GetCurrentDirectoryW")) {
        uint32_t sp = cpu.g.r[4], t = sp - 0x3000u, save[4]; int full = IS("GetFullPathNameW");
        for (j = 0; j < 4; j++) save[j] = r32(sp + 4 + 4 * (uint32_t)j);
        if (full) { snprintf(str(t), 1000, "%s", narrow(a[0])); w32(sp + 4, t); w32(sp + 8, 1000); w32(sp + 12, t + 0x400); w32(sp + 16, 0); api("_GetFullPathNameA@16", sp); }
        else { w32(sp + 4, 1000); w32(sp + 8, t + 0x400); api("_GetCurrentDirectoryA@8", sp); }
        for (j = 0; j < 4; j++) w32(sp + 4 + 4 * (uint32_t)j, save[j]);
        *eax = wide_out(str(t + 0x400), full ? a[2] : a[1], full ? a[1] : a[0]);
        if (full && a[3] && *eax < a[1]) { const char *q = str(t + 0x400), *b = base_name(q); w32(a[3], *b ? a[2] + 2 * (uint32_t)(b - q) : 0); }
        return 1;
    }
    if (IS("GetVersion")) *eax = WINDOWS;
    else if (IS("HeapCreate")) *eax = 0x300;
    else if (IS("GetTickCount")) *eax = (uint32_t)(time(NULL) * 1000u);
    else if (IS("CopyFileA")) *eax = copy_file(str(a[0]), str(a[1]), a[2]);
    else if (IS("GetTempPathA")) { if (a[0] > 3) { memcpy(str(a[1]), "D:\\", 4); *eax = 3; } else *eax = 4; }
    else if (IS("GetTempFileNameA")) *eax = temp_file_name(a[0], a[1], a[2], a[3]);
    else if (IS("SearchPathA")) *eax = search_path(a);
    else if (IS("CharNextA")) *eax = a[0] + (mem[a[0] & MASK] != 0);
    else if (IS("wsprintfA")) *eax = wsprintf_a(a[0], a[1], cpu.g.r[4] + 12);
    else if (IS("SendMessageA")) *eax = 0;                      /* progress reports to an IDE that is not there */
    else if (IS("FormatMessageA")) *eax = format_message(a);
    else if (IS("CLSIDFromString")) *eax = clsid_from_string(a[0], a[1]);
    else if (IS("HeapAlloc")) *eax = heap_alloc(a[2]);
    else if (IS("HeapFree")) { heap_free(a[2]); *eax = 1; }
    else if (IS("HeapSize")) *eax = r32(a[2] - 8);
    else if (IS("HeapReAlloc")) {                              /* (heap, flags, block, size); flag 0x10: in place only */
        uint32_t old = a[2] ? r32(a[2] - 8) : 0;
        if (!a[2]) *eax = 0;
        else if (a[3] + 8 <= r32(a[2] - 4)) { if (a[3] > old) memset(mem + a[2] + old, 0, a[3] - old); w32(a[2] - 8, a[3]); *eax = a[2]; }
        else if (a[1] & 0x10) *eax = fail(8, 0);
        else if ((*eax = heap_alloc(a[3]))) { memcpy(mem + *eax, mem + a[2], old); heap_free(a[2]); }
    }
    else if (IS("LocalAlloc")) *eax = heap_alloc(a[1]);
    else if (IS("LocalFree")) { heap_free(a[0]); *eax = 0; }
    else if (IS("VirtualAlloc")) {
        *eax = virtual_alloc(a[0], a[1], a[2]);
        if (getenv("MSC7_TRACE")) fprintf(stderr, "VirtualAlloc(%08x, %x, %x) = %08x\n", (unsigned)a[0], (unsigned)a[1], (unsigned)a[2], (unsigned)*eax);
    }
    else if (IS("VirtualFree")) *eax = virtual_free(a[0], a[1], a[2]);
    else if (IS("SetEnvironmentVariableA")) { set_env(str(a[0]), a[1] ? str(a[1]) : NULL); *eax = 1; }
    else if (IS("CreateFileMappingA")) *eax = map_create(a);
    else if (IS("MapViewOfFileEx")) *eax = map_view(a);
    else if (IS("MapViewOfFile")) { uint32_t v[6]; memcpy(v, a, 5 * sizeof *v); v[5] = 0; *eax = map_view(v); }   /* no sixth argument to read */
    else if (IS("UnmapViewOfFile")) *eax = unmap_view(a[0]);
    else if (IS("CloseHandle") && a[0] - MAPH < 64) {           /* views stay valid until unmapped; the file stays open for them */
        maps[a[0] - MAPH].used = 0; if (maps[a[0] - MAPH].fd >= 0) close(maps[a[0] - MAPH].fd);
        *eax = 1;
    } else if (IS("CreateSemaphoreA") || IS("CreateMutexA")) *eax = 0x00700000u;   /* one thread: never contended */
    else if (IS("ReleaseMutex") || IS("SetEvent") || IS("InitializeCriticalSectionAndSpinCount") || IS("SetProcessWorkingSetSize") ||
             IS("CryptReleaseContext") || IS("LockFile") || IS("UnlockFile")) *eax = 1;
    else if (IS("CryptAcquireContextA")) { w32(a[0], 1); *eax = 1; }
    else if (IS("CryptGenRandom")) { memset(str(a[2]), 0, a[1]); *eax = 1; }   /* fixed, so that runs agree */
    else if (IS("OpenEventA") || IS("OpenFileMappingA")) *eax = fail(2, 0);   /* no IDE and no other build around */
    else if (IS("WaitForMultipleObjects") || IS("HeapCompact")) *eax = 0;
    else if (IS("GetConsoleCP") || IS("GetConsoleOutputCP")) *eax = 437;
    else if (IS("QueryPerformanceCounter")) { w32(a[0], 0x12345678u); w32(a[0] + 4, 0); *eax = 1; }
    else if (IS("GetComputerNameA")) { memcpy(str(a[0]), "HOST", 5); w32(a[1], 4); *eax = 1; }
    else if (IS("GetDiskFreeSpaceExA")) { for (j = 1; j < 4; j++) if (a[j]) { w32(a[j], 0x80000000u); w32(a[j] + 4, 0); } *eax = 1; }
    else if (IS("UuidCreate")) { for (j = 0; j < 16; j++) mem[(a[0] + (uint32_t)j) & MASK] = (uint8_t)(0x11 * (j & 7) + 0x40); *eax = 0; }   /* the id of a PDB: random in the original, fixed here */
    else if (IS("VirtualQuery")) {                      /* free ranges as they are: ILINK32 looks for a gap this way. The rest counts as committed */
        uint32_t page = a[0] & ~0xfffu, f[7], next = SPACE_END; int k;
        if (a[0] >= 0x7fff0000u) return *eax = fail(87, 0), 1;
        if (!spans) take(0x1000, 0x1000);
        for (k = 0; k < nspans && spans[k].at + spans[k].len <= page; k++) ;
        if (page - 0x40000000u < 0x10000u) { f[0] = page; f[1] = 0x40000000u; f[2] = 1; f[3] = 0x40010000u - page; f[4] = 0x2000; f[5] = 0; f[6] = 0x20000; }     /* see take_at */
        else if (k < nspans && spans[k].at <= page) {
            next = spans[k].at + spans[k].len; if (page < 0x40000000u && next > 0x40000000u) next = 0x40000000u;
            f[0] = page; f[1] = f[2] = 0; f[3] = next - page; f[4] = 0x10000; f[5] = 1; f[6] = 0;
        } else {
            int in = module_at(page);
            if (k < nspans) next = spans[k].at;
            f[0] = page; f[1] = in >= 0 ? md[in].base : page; f[2] = 4; f[3] = next > page ? ((next + 0xfffu) & ~0xfffu) - page : 0x1000; f[4] = 0x1000; f[5] = 4; f[6] = 0x20000;
        }
        memcpy(str(a[1]), f, sizeof f); *eax = sizeof f;
    }
    /* 16-bit style memory: a handle is the block itself */
    else if (IS("GlobalAlloc")) { *eax = heap_alloc(a[1]); }
    else if (IS("GlobalLock") || IS("GlobalHandle")) *eax = a[0];
    else if (IS("GlobalUnlock") || IS("GlobalFlags")) *eax = 0;
    else if (IS("GlobalFree")) { heap_free(a[0]); *eax = 0; }
    else if (IS("GlobalSize")) *eax = a[0] ? r32(a[0] - 8) : 0;
    else if (IS("GlobalReAlloc")) {
        uint32_t old = r32(a[0] - 8);
        if ((*eax = heap_alloc(a[1]))) { memcpy(str(*eax), str(a[0]), old < a[1] ? old : a[1]); heap_free(a[0]); }
    }
    else if (IS("_lopen") || IS("_lcreat")) {
        char path[700]; int fd, make = IS("_lcreat"); host_path(str(a[0]), path, sizeof path);
        fd = open(path, (make ? O_RDWR | O_CREAT | O_TRUNC : (a[1] & 3) == 1 ? O_WRONLY : (a[1] & 3) == 2 ? O_RDWR : O_RDONLY) | O_BINARY, 0666);
        *eax = fd < 0 ? fail(2, BAD) : newh(fd);
    }
    else if (IS("_lread")) { int n_ = (int)read(fd_of(a[0]), str(a[1]), a[2]); *eax = n_ < 0 ? fail(6, BAD) : (uint32_t)n_; }
    else if (IS("_llseek")) { long at_ = (long)lseek(fd_of(a[0]), (int32_t)a[1], a[2] == 1 ? SEEK_CUR : a[2] == 2 ? SEEK_END : SEEK_SET); *eax = at_ < 0 ? fail(6, BAD) : (uint32_t)at_; }
    else if (IS("_lclose")) { int fd = fd_of(a[0]); if (a[0] < 1024) files[a[0]] = 0; if (fd > 2) close(fd); *eax = fd < 0 ? BAD : 0; }
    else if (IS("lstrcatA")) { strcat(str(a[0]), str(a[1])); *eax = a[0]; }
    else if (IS("lstrcmpA")) { int d = strcmp(str(a[0]), str(a[1])); *eax = d < 0 ? BAD : d > 0; }
    else if (IS("IsCharAlphaA")) *eax = isalpha((int)(a[0] & 0xff)) != 0;
    else if (IS("IsCharAlphaNumericA")) *eax = isalnum((int)(a[0] & 0xff)) != 0;
    else if (IS("CharLowerBuffA")) { for (j = 0; j < (int)a[1]; j++) mem[(a[0] + (uint32_t)j) & MASK] = (uint8_t)tolower(mem[(a[0] + (uint32_t)j) & MASK]); *eax = a[1]; }
    else if (IS("GetKeyboardType")) *eax = a[0] == 0 ? 4 : a[0] == 2 ? 12 : 0;        /* Delphi asks whether it is a Japanese one */
    else if (IS("CreateEventA")) *eax = 0x7ff10000u;                                  /* one thread: nobody waits on it */
    else if (IS("EnumCalendarInfoA") || IS("DestroyWindow")) *eax = 1;
    else if (IS("FreeResource")) *eax = 0;
    else if (IS("LocalFileTimeToFileTime")) { memcpy(str(a[1]), str(a[0]), 8); *eax = 1; }
    else if (IS("DosDateTimeToFileTime")) {
        struct tm t; long y, era, yoe, doy, doe, mo; uint64_t v; memset(&t, 0, sizeof t);
        y = 1980 + (long)((a[0] >> 9) & 127); mo = (long)((a[0] >> 5) & 15); y -= mo <= 2; era = y / 400; yoe = y - era * 400;
        doy = (153 * (mo + (mo > 2 ? -3 : 9)) + 2) / 5 + (long)(a[0] & 31) - 1; doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
        v = (uint64_t)((long long)(era * 146097 + doe - 719468) * 86400 + (long long)((a[1] >> 11) & 31) * 3600 + ((a[1] >> 5) & 63) * 60 + (a[1] & 31) * 2 + 11644473600ll) * 10000000ull;
        w32(a[2], (uint32_t)v); w32(a[2] + 4, (uint32_t)(v >> 32)); *eax = 1;
    }
    else if (IS("SysStringLen")) *eax = a[0] ? r32(a[0] - 4) / 2 : 0;
    else if (IS("SysAllocStringLen") || IS("SysReAllocStringLen")) {
        int again = IS("SysReAllocStringLen"); uint32_t from = a[again], n_ = a[again + 1], at = heap_alloc(2 * n_ + 6);
        if (at) { w32(at, 2 * n_); if (from) memcpy(str(at + 4), str(from), 2 * n_); w16(at + 4 + 2 * n_, 0); at += 4; }
        if (again) { if (r32(a[0])) heap_free(r32(a[0]) - 4); w32(a[0], at); *eax = at != 0; } else *eax = at;
    }
    else if (IS("VariantClear")) { memset(str(a[0]), 0, 16); *eax = 0; }
    else if (IS("SysFreeString")) { if (a[0]) heap_free(a[0] - 4); *eax = 0; }        /* a length in bytes, then the text */
    else if (IS("SysAllocString")) {
        uint32_t n = 0, at;
        if (a[0]) { while (m16(a[0] + 2 * n)) n++; at = heap_alloc(2 * n + 6); if (at) { w32(at, 2 * n); memcpy(str(at + 4), str(a[0]), 2 * n + 2); } *eax = at ? at + 4 : 0; } else *eax = 0;
    }
    else if (IS("CheckSumMappedFile")) {                /* IMAGEHLP: the 16-bit sum of the file without its checksum field, plus the length */
        uint32_t base = a[0], len = a[1], h = base + r32(base + 0x3c), old = r32(h + 88), k, sum = 0;
        for (k = 0; k + 1 < len; k += 2) { sum += m16(base + k); sum = (sum & 0xffff) + (sum >> 16); }
        if (len & 1) { sum += mem[(base + len - 1) & MASK]; sum = (sum & 0xffff) + (sum >> 16); }
        for (k = 0; k < 2; k++) { uint32_t part = k ? old >> 16 : old & 0xffff; sum = sum >= part ? sum - part : sum - part - 1; sum = (sum & 0xffff); }
        w32(a[2], old); w32(a[3], sum + len); *eax = h;
    }
    else if (IS("StringFromGUID2")) {
        const uint8_t *g = (const uint8_t *)str(a[0]); char text[40];
        snprintf(text, sizeof text, "{%08X-%04X-%04X-%02X%02X-%02X%02X%02X%02X%02X%02X}", (unsigned)r32(a[0]), (unsigned)m16(a[0] + 4), (unsigned)m16(a[0] + 6),
                 g[8], g[9], g[10], g[11], g[12], g[13], g[14], g[15]);
        if (a[2] < 39) *eax = 0; else { for (j = 0; j < 39; j++) w16(a[1] + 2 * (uint32_t)j, (uint16_t)text[j]); *eax = 39; }
    }
    else if (IS("GetErrorInfo")) { if (a[1]) w32(a[1], 0); *eax = 1; }                /* S_FALSE: there is none */
    else if (IS("LockResource")) *eax = a[0];
    else if (IS("IsDBCSLeadByte")) *eax = 0;
    else if (IS("lstrcpynA")) { for (j = 0; j + 1 < (int)a[2] && str(a[1])[j]; j++) str(a[0])[j] = str(a[1])[j]; if (a[2]) str(a[0])[j] = 0; *eax = a[0]; }
    else if (IS("lstrlenW")) { for (j = 0; m16(a[0] + 2 * (uint32_t)j); j++) ; *eax = (uint32_t)j; }
    else if (IS("ReleaseSemaphore") || IS("SetThreadPriority") || IS("SetFileTime")) *eax = 1;
    else if (IS("Sleep") || IS("DebugBreak") || IS("GetConsoleScreenBufferInfo") ||
             IS("CoInitialize") || IS("CoUninitialize")) *eax = 0;
    else if (IS("SystemTimeToFileTime")) {
        struct tm t; memset(&t, 0, sizeof t);
        t.tm_year = (int)m16(a[0]) - 1900; t.tm_mon = (int)m16(a[0] + 2) - 1; t.tm_mday = (int)m16(a[0] + 6);
        {   int y = t.tm_year + 1900, mo = t.tm_mon + 1; y -= mo <= 2;           /* days since 1970, no time zone */
            { long era = y / 400, yoe = y - era * 400, doy = (153 * (mo + (mo > 2 ? -3 : 9)) + 2) / 5 + t.tm_mday - 1;
              long days = era * 146097 + yoe * 365 + yoe / 4 - yoe / 100 + doy - 719468;
              filetime(a[1], (time_t)(days * 86400 + (long)m16(a[0] + 8) * 3600 + (long)m16(a[0] + 10) * 60 + (long)m16(a[0] + 12))); } }
        *eax = 1;
    }
    else if (IS("GetDiskFreeSpaceA")) {                         /* 2 GB free on a 4 GB volume, fixed so runs agree */
        static const uint32_t v[4] = {8, 512, 0x80000, 0x100000};
        for (j = 0; j < 4; j++) if (a[1 + j]) w32(a[1 + j], v[j]);
        *eax = 1;
    }
    else if (IS("GetCommandLineW")) {
        for (j = 0; str(CMD)[j] && j < 0x1fff; j++) w16(CMDW + 2 * j, (uint8_t)str(CMD)[j]);
        w16(CMDW + 2 * j, 0); *eax = CMDW;
    }
    else if (IS("HeapDestroy") || IS("HeapValidate") || IS("DisableThreadLibraryCalls") || IS("DeleteCriticalSection") ||
             IS("FreeEnvironmentStringsA") || IS("FreeEnvironmentStringsW") || IS("IsValidLocale") || IS("IsValidCodePage")) *eax = 1;
    else if (IS("InterlockedIncrement") || IS("InterlockedDecrement")) { *eax = r32(a[0]) + (IS("InterlockedIncrement") ? 1u : BAD); w32(a[0], *eax); }
    else if (IS("InterlockedExchange")) { *eax = r32(a[0]); w32(a[0], a[1]); }
    else if (IS("SetErrorMode") || IS("SetUnhandledExceptionFilter") || IS("IsBadReadPtr") || IS("IsBadWritePtr") || IS("IsBadCodePtr")) *eax = 0;
    else if (IS("SetLastError")) { lasterr = a[0]; *eax = 0; }
    else if (IS("GetEnvironmentStringsW")) {
        const char *e = str(ENVA); uint32_t out = 0x222000u, k = 0;
        while (*e && k < 0xfffeu) {
            while (*e && k < 0xfffeu) w16(out + 2 * k++, (uint8_t)*e++);
            w16(out + 2 * k++, 0); e++;
        }
        w16(out + 2 * k, 0);
        *eax = out;
    }
    else if (IS("GetUserDefaultLCID")) *eax = 0x409;
    else if (IS("GetCurrentThread")) *eax = BAD - 1;
    else if (IS("GetStartupInfoA")) { memset(str(a[0]), 0, 68); w32(a[0], 68); *eax = 0; }
    else if (IS("GetFileType")) {
        struct stat st; int fd = fd_of(a[0]);
        if (fd < 0 || fstat(fd, &st)) *eax = 0;
        else *eax = S_ISCHR(st.st_mode) ? 2 : S_ISREG(st.st_mode) ? 1 : 3;
    } else if (IS("GetStringTypeA")) {                          /* (locale, type, text, length, out) */
        n = (int32_t)a[3] < 0 ? (int)strlen(str(a[2])) + 1 : (int)a[3];
        for (j = 0; j < n; j++) { int ch = mem[(a[2] + j) & MASK];
            w16(a[4] + 2 * j, ctype_1252(ch)); }
        *eax = 1;
    } else if (IS("GetStringTypeW") && a[0] == 1) {             /* (type, text, length, out): the run-time's ctype table */
        n = (int32_t)a[2];
        if (n < 0) { for (n = 0; m16(a[1] + 2 * (uint32_t)n); n++) ; n++; }
        for (j = 0; j < n; j++) { int ch = (int)m16(a[1] + 2 * (uint32_t)j); int b = cp1252_byte(ch); w16(a[3] + 2 * (uint32_t)j, b >= 0 ? ctype_1252(b) : 0x10); }
        *eax = 1;
    } else if (IS("CompareStringA") || IS("CompareStringW")) {   /* (locale, flags, s1, n1, s2, n2): 1 less, 2 equal, 3 greater */
        int wide = IS("CompareStringW"), step = wide ? 2 : 1, len[2], k, x = 0, y = 0;
        for (k = 0; k < 2; k++) {
            uint32_t q = a[2 + 2 * k]; n = (int32_t)a[3 + 2 * k];
            if (n < 0) for (n = 0; mem[(q + step * n) & MASK] || (wide && mem[(q + step * n + 1) & MASK]); n++) ;
            len[k] = n;
        }
        for (j = 0; j < len[0] || j < len[1]; j++) {
            x = j < len[0] ? (wide ? (int)m16(a[2] + 2 * j) : mem[(a[2] + j) & MASK]) : -1;
            y = j < len[1] ? (wide ? (int)m16(a[4] + 2 * j) : mem[(a[4] + j) & MASK]) : -1;
            if (a[1] & 1) { if (x >= 0 && x < 128) x = tolower(x); if (y >= 0 && y < 128) y = tolower(y); }
            if (x != y) break;
        }
        *eax = x < y ? 1 : x > y ? 3 : 2;
    } else if (IS("LCMapStringA") || IS("LCMapStringW")) {      /* (locale, flags, in, inlen, out, outlen): case only */
        int wide = IS("LCMapStringW"), step = wide ? 2 : 1; n = (int32_t)a[3];
        if (n < 0) { for (n = 0; mem[(a[2] + step * n) & MASK] || (wide && mem[(a[2] + step * n + 1) & MASK]); n++) ; n++; }
        if (a[5]) {
            if (n > (int)a[5]) { lasterr = 122; *eax = 0; return 1; }
            for (j = 0; j < n; j++) {
                int ch = wide ? (int)m16(a[2] + 2 * j) : mem[(a[2] + j) & MASK];
                if (ch < 128) ch = a[1] & 0x100 ? tolower(ch) : a[1] & 0x200 ? toupper(ch) : ch;
                if (wide) w16(a[4] + 2 * j, (uint16_t)ch); else mem[(a[4] + j) & MASK] = (uint8_t)ch;
            }
        }
        *eax = (uint32_t)n;
    }
    /* Visual C++ 7.1 and 8.0 SP1 additions */
    else if (IS("InitializeCriticalSectionAndSpinCount")) *eax = 1;
    else if (IS("IsDebuggerPresent")) *eax = 0;
    else if (IS("GetConsoleOutputCP") || IS("GetConsoleCP")) *eax = 1252;
    else if (IS("GetUserDefaultUILanguage")) *eax = 0x409;
    else if (IS("QueryPerformanceCounter")) { qpc_counter += 1000ull; w32(a[0], (uint32_t)qpc_counter); w32(a[0] + 4, (uint32_t)(qpc_counter >> 32)); *eax = 1; }
    else if (IS("InterlockedCompareExchange")) { uint32_t old = r32(a[0]); if (old == a[2]) w32(a[0], a[1]); *eax = old; }
    else if (IS("CreateEventA") || IS("CreateEventW")) {
        if (gt_nev >= MAX_EV) die("too many events");
        gt_ev[gt_nev].used = 1; gt_ev[gt_nev].manual = (a[1] != 0); gt_ev[gt_nev].signaled = (a[2] != 0);
        *eax = EV_BASE + (uint32_t)gt_nev++;
    }
    else if (IS("ResetEvent")) { if (a[0] - EV_BASE < (uint32_t)gt_nev) gt_ev[a[0] - EV_BASE].signaled = 0; *eax = 1; }
    else if (IS("GetCurrentThreadId")) { gt_init_main(); *eax = gt_thr[gt_cur].tid; }
    else if (IS("TlsGetValue")) { lasterr = 0; *eax = a[0] < 64 ? gt_thr[gt_cur].tls[a[0]] : 0; }
    else if (IS("TlsSetValue")) { if (a[0] >= 64) *eax = 0; else { gt_thr[gt_cur].tls[a[0]] = a[1]; *eax = 1; } }
    else if (IS("CreateMutexA") || IS("CreateMutexW") ||
             IS("OpenEventA") || IS("OpenEventW") || IS("CreateSemaphoreW")) *eax = 0x00700000u;
    else if (IS("ReleaseMutex") || IS("SetProcessWorkingSetSize") || IS("ResumeThread") ||
             IS("LockFile") || IS("UnlockFile") || IS("LockFileEx") || IS("UnlockFileEx") ||
             IS("Beep") || IS("SetLocalTime") || IS("UnregisterClassA") || IS("SetFileAttributesW") ||
             IS("CryptAcquireContextA") || IS("CryptAcquireContextW") || IS("CryptReleaseContext") ||
             IS("CryptCreateHash") || IS("CryptDestroyHash") || IS("CryptHashData")) {
        if ((IS("CryptAcquireContextA") || IS("CryptAcquireContextW")) && a[0]) w32(a[0], 0x00710000u);
        if (IS("CryptCreateHash") && a[4]) w32(a[4], 0x00720000u);
        *eax = 1;
    }
    else if (IS("CryptGenRandom")) {
        uint32_t k; static uint32_t rng = 0x9e3779b9u;
        for (k = 0; k < a[1]; k++) { rng = rng * 1664525u + 1013904223u; mem[(a[2] + k) & MASK] = (uint8_t)(rng >> 16); }
        *eax = 1;
    }
    else if (IS("CryptGetHashParam")) {
        if (a[1] == 2 && a[3]) { uint32_t sz = r32(a[3]); if (a[2] && sz) memset(mem + (a[2] & MASK), 0x42, sz < 16 ? sz : 16); w32(a[3], 16); }
        *eax = 1;
    }
    else if (IS("TerminateProcess")) { exited = (int)a[1]; *eax = 1; }
    else if (IS("ExitThread")) { if (gt_cur > 0) gt_exit_cur(); else { exited = (int)a[0]; *eax = 0; } }
    else if (IS("IsDBCSLeadByte")) *eax = 0;
    else if (IS("OpenFileMappingA") || IS("OpenFileMappingW")) *eax = fail(2, 0);
    else if (IS("OpenProcess")) *eax = BAD;
    else if (IS("DeviceIoControl")) *eax = fail(1, 0);
    else if (IS("GetDiskFreeSpaceExA") || IS("GetDiskFreeSpaceExW")) {
        if (a[1]) { w32(a[1], 0x80000000u); w32(a[1] + 4, 0); }
        if (a[2]) { w32(a[2], 0); w32(a[2] + 4, 1); }
        if (a[3]) { w32(a[3], 0x80000000u); w32(a[3] + 4, 0); }
        *eax = 1;
    }
    else if (IS("GetCurrentDirectoryW")) {
        if (a[0] < 4) *eax = 4; else { widen_to(a[1], "D:\\", a[0]); *eax = 3; }
    }
    else if (IS("SetCurrentDirectoryW")) *eax = 1;
    else if (IS("GetSystemDirectoryW")) {
        const char *sd = "C:\\WINDOWS\\SYSTEM32"; uint32_t len = (uint32_t)strlen(sd);
        if (a[1] <= len) *eax = len + 1; else { widen_to(a[0], sd, a[1]); *eax = len; }
    }
    else if (IS("GetTempPathW")) { if (a[0] > 2) { widen_to(a[1], ".\\", a[0]); *eax = 2; } else *eax = 3; }
    else if (IS("GetTempFileNameW")) {
        char d[300], p[32], name[360], host[600]; FILE *f; uint32_t k = a[2] ? a[2] : 1; size_t dn;
        narrow_to(a[0], d, sizeof d); narrow_to(a[1], p, sizeof p); dn = strlen(d);
        for (;;) {
            snprintf(name, sizeof name, "%.200s%s%.3s%X.TMP", d, dn && d[dn - 1] != '\\' && d[dn - 1] != '/' ? "\\" : "", p, (unsigned)(k & 0xffff));
            if (a[2]) break;
            host_path(name, host, sizeof host);
            if ((f = fopen(host, "rb"))) { fclose(f); if (++k > 0xffff) { *eax = fail(80, 0); return 1; } continue; }
            if (!(f = fopen(host, "wb"))) { *eax = fail(5, 0); return 1; }
            fclose(f); break;
        }
        widen_to(a[3], name, 260); *eax = k;
    }
    else if (IS("GetStartupInfoW")) { memset(str(a[0]), 0, 68); w32(a[0], 68); *eax = 0; }
    else if (IS("GetEnvironmentVariableW")) {
        char nm[256], val[2048]; uint32_t r;
        narrow_to(a[0], nm, sizeof nm); lasterr = 0;
        r = get_env_var(nm, val, sizeof val);
        if (!r && lasterr) *eax = 0;
        else if (strlen(val) >= a[2]) *eax = (uint32_t)strlen(val) + 1;
        else { widen_to(a[1], val, a[2]); *eax = (uint32_t)strlen(val); }
    }
    else if (IS("SetEnvironmentVariableW")) {
        char nm[256], val[2048]; narrow_to(a[0], nm, sizeof nm);
        if (a[1]) narrow_to(a[1], val, sizeof val);
        set_env(nm, a[1] ? val : NULL); *eax = 1;
    }
    else if (IS("ExpandEnvironmentStringsA")) {
        char buf[1024]; uint32_t need = expand_env(str(a[0]), buf, sizeof buf);
        if (a[1] && a[2] >= need) strcpy(str(a[1]), buf);
        *eax = need;
    }
    else if (IS("ExpandEnvironmentStringsW")) {
        char src[1024], buf[1024]; uint32_t need;
        narrow_to(a[0], src, sizeof src); need = expand_env(src, buf, sizeof buf);
        if (a[1] && a[2] >= need) widen_to(a[1], buf, a[2]);
        *eax = need;
    }
    else if (IS("GetFullPathNameW")) {
        char s[700], full[700], *p, *last; size_t len;
        narrow_to(a[0], s, sizeof s);
        if (s[0] && s[1] == ':') snprintf(full, sizeof full, "%s", s);
        else snprintf(full, sizeof full, "D:%s%s", s[0] == '\\' || s[0] == '/' ? "" : "\\", s);
        for (p = full; *p; p++) if (*p == '/') *p = '\\';
        len = strlen(full);
        if (len >= a[1]) *eax = (uint32_t)len + 1;
        else {
            widen_to(a[2], full, a[1]);
            if (a[3]) { last = strrchr(full, '\\'); w32(a[3], last && last[1] ? a[2] + 2u * (uint32_t)(last + 1 - full) : 0); }
            *eax = (uint32_t)len;
        }
    }
    else if (IS("GetShortPathNameW") || IS("GetLongPathNameW")) {
        uint32_t len = wlen(a[0]);
        if (len >= a[2]) *eax = len + 1;
        else { uint32_t k; for (k = 0; k <= len; k++) w16(a[1] + 2 * k, m16(a[0] + 2 * k)); *eax = len; }
    }
    else if (IS("GetDriveTypeW")) { int dl = toupper((int)(a[0] ? m16(a[0]) : 0) & 0xff); *eax = (dl == 'C' || dl == 'D') ? 3 : 1; }
    else if (IS("_getdrives")) *eax = 0xc;
    else if (IS("GetComputerNameA")) { if (a[1] && r32(a[1]) >= 6) { strcpy(str(a[0]), "AESIR"); w32(a[1], 5); *eax = 1; } else { if (a[1]) w32(a[1], 6); *eax = fail(111, 0); } }
    else if (IS("GetComputerNameW")) { if (a[1] && r32(a[1]) >= 6) { widen_to(a[0], "AESIR", r32(a[1])); w32(a[1], 5); *eax = 1; } else { if (a[1]) w32(a[1], 6); *eax = fail(111, 0); } }
    else if (IS("GetFileAttributesExW")) {
        char s[700], hp[700]; struct stat st; narrow_to(a[0], s, sizeof s); host_path(s, hp, sizeof hp);
        if (stat(hp, &st)) *eax = fail(2, 0);
        else {
            memset(str(a[2]), 0, 36);
            w32(a[2], S_ISDIR(st.st_mode) ? 0x10 : 0x20);
            filetime(a[2] + 4, st.st_mtime); filetime(a[2] + 12, st.st_mtime); filetime(a[2] + 20, st.st_mtime);
            w32(a[2] + 28, (uint32_t)((uint64_t)st.st_size >> 32)); w32(a[2] + 32, (uint32_t)st.st_size);
            *eax = 1;
        }
    }
    else if (IS("CreateDirectoryA") || IS("CreateDirectoryW")) {
        char s[700], hp[700]; if (IS("CreateDirectoryW")) narrow_to(a[0], s, sizeof s); else snprintf(s, sizeof s, "%s", str(a[0]));
        host_path(s, hp, sizeof hp); *eax = mkdir(hp, 0755) ? fail(errno == EEXIST ? 183 : 3, 0) : 1;
    }
    else if (IS("RemoveDirectoryA") || IS("RemoveDirectoryW")) {
        char s[700], hp[700]; if (IS("RemoveDirectoryW")) narrow_to(a[0], s, sizeof s); else snprintf(s, sizeof s, "%s", str(a[0]));
        host_path(s, hp, sizeof hp); *eax = rmdir(hp) ? fail(2, 0) : 1;
    }
    else if (IS("DeleteFileW")) {
        char s[700], hp[700]; narrow_to(a[0], s, sizeof s); host_path(s, hp, sizeof hp);
        *eax = getenv("KEEP") ? 1 : (unlink(hp) ? fail(2, 0) : 1);
    }
    else if (IS("CopyFileW")) { char s1[700], s2[700]; narrow_to(a[0], s1, sizeof s1); narrow_to(a[1], s2, sizeof s2); *eax = copy_file(s1, s2, a[2]); }
    else if (IS("MoveFileW")) {
        char s1[700], s2[700], h1[700], h2[700]; narrow_to(a[0], s1, sizeof s1); narrow_to(a[1], s2, sizeof s2);
        host_path(s1, h1, sizeof h1); host_path(s2, h2, sizeof h2); *eax = rename(h1, h2) ? fail(2, 0) : 1;
    }
    else if (IS("FindFirstFileW")) {
        char s[700], hp[700], *slash; uint32_t h, tmp_a = 0x1fc000u;
        narrow_to(a[0], s, sizeof s); host_path(s, hp, sizeof hp);
        h = newh(-1); slash = strrchr(hp, '/');
        if (!slash) { files[h] = 0; *eax = fail(2, BAD); return 1; }
        *slash = 0; snprintf(finds[h].dir, sizeof finds[h].dir, "%s", hp); snprintf(finds[h].pat, sizeof finds[h].pat, "%s", slash + 1);
        finds[h].d = opendir(hp);
        if (!finds[h].d || !find_next(h, tmp_a)) { if (finds[h].d) closedir(finds[h].d); finds[h].d = NULL; files[h] = 0; *eax = fail(2, BAD); return 1; }
        fill_find_data_w(a[1], tmp_a); *eax = h;
    }
    else if (IS("FindNextFileW")) {
        uint32_t tmp_a = 0x1fc000u;
        if (!find_next(a[0], tmp_a)) *eax = 0;
        else { fill_find_data_w(a[1], tmp_a); *eax = 1; }
    }
    else if (IS("CreateFileMappingW")) { *eax = map_create(a); }
    else if (IS("LocalFileTimeToFileTime")) { memcpy(mem + (a[1] & MASK), mem + (a[0] & MASK), 8); *eax = 1; }
    else if (IS("FormatMessageW")) *eax = format_message_w(a);
    else if (IS("lstrlenW")) *eax = wlen(a[0]);
    else if (IS("lstrcmpiW")) {
        uint32_t p1 = a[0], p2 = a[1]; int c1, c2;
        do { c1 = tolower((int)m16(p1) & 0xff); c2 = tolower((int)m16(p2) & 0xff); p1 += 2; p2 += 2; } while (c1 && c1 == c2);
        *eax = (uint32_t)(c1 - c2);
    }
    else if (IS("lstrcpynA")) {
        uint32_t k = 0;
        if (a[2]) {
            while (k + 1 < a[2] && mem[(a[1] + k) & MASK]) { mem[(a[0] + k) & MASK] = mem[(a[1] + k) & MASK]; k++; }
            mem[(a[0] + k) & MASK] = 0;
        }
        *eax = a[0];
    }
    else if (IS("WriteConsoleA") || IS("WriteConsoleW")) {
        int fd = fd_of(a[0]); uint32_t k;
        if (fd < 0) *eax = fail(6, 0);
        else {
            if (IS("WriteConsoleA")) { ssize_t w = write(fd, str(a[1]), a[2]); (void)w; }
            else for (k = 0; k < a[2]; k++) { char ch = (char)m16(a[1] + 2 * k); ssize_t w = write(fd, &ch, 1); (void)w; }
            if (a[3]) w32(a[3], a[2]);
            *eax = 1;
        }
    }
    else if (IS("RegOpenKeyExW") || IS("RegQueryValueExW")) *eax = 2;
    else if (IS("SHGetFolderPathW")) *eax = 0x80004005u;
    /* Visual C++ 2012 (11.0 / 17.00.61030) additions */
    else if (IS("EncodePointer") || IS("DecodePointer")) *eax = a[0] ^ 0x5a3c9e17u;
    else if (IS("AreFileApisANSI") || IS("TryEnterCriticalSection") || IS("SwitchToThread")) *eax = IS("SwitchToThread") ? 0 : 1;
    else if (IS("IsProcessorFeaturePresent")) {
        /* Match UC_CPU_X86_PENTIUM3: 2=CMPXCHG8B, 3=MMX, 6=SSE, 8=RDTSC, 12=NX (no SSE2/SSE4.2 to avoid Unicorn 2.1.4 pcmpistri bug). */
        *eax = (a[0] == 2 || a[0] == 3 || a[0] == 6 || a[0] == 8 || a[0] == 12) ? 1 : 0;
    }
    else if (IS("QueryPerformanceFrequency")) {
        w32(a[0], 10000000u); w32(a[0] + 4, 0); *eax = 1;
    }
    else if (IS("GetVersionExW")) {
        uint32_t sz = r32(a[0]);
        if (sz >= 276) {
            memset(str(a[0]) + 4, 0, sz < 284 ? sz - 4 : 280);
            w32(a[0] + 4, 6); w32(a[0] + 8, 1); w32(a[0] + 12, 7601); w32(a[0] + 16, 2);
            *eax = 1;
        } else *eax = fail(87, 0);
    }
    else if (IS("InitializeSRWLock") || IS("AcquireSRWLockExclusive") || IS("AcquireSRWLockShared") ||
             IS("ReleaseSRWLockExclusive") || IS("ReleaseSRWLockShared")) *eax = 0;
    else if (IS("InitializeSListHead")) { w32(a[0], 0); w32(a[0] + 4, 0); *eax = 0; }
    else if (IS("InterlockedPushEntrySList")) {
        uint32_t head = r32(a[0]), meta = r32(a[0] + 4);
        w32(a[1], head); w32(a[0], a[1]);
        w32(a[0] + 4, ((meta & 0xffffu) + 1u) | ((((meta >> 16) + 1u) & 0xffffu) << 16));
        *eax = head;
    }
    else if (IS("InterlockedPopEntrySList")) {
        uint32_t head = r32(a[0]), meta = r32(a[0] + 4);
        if (head) {
            w32(a[0], r32(head));
            w32(a[0] + 4, ((meta & 0xffffu) - 1u) | ((((meta >> 16) + 1u) & 0xffffu) << 16));
        }
        *eax = head;
    }
    else if (IS("InterlockedFlushSList")) {
        uint32_t head = r32(a[0]), meta = r32(a[0] + 4);
        w32(a[0], 0); w32(a[0] + 4, ((meta >> 16) + 1u) << 16);
        *eax = head;
    }
    else if (IS("QueryDepthSList")) *eax = r32(a[0] + 4) & 0xffffu;
    else if (IS("InterlockedCompareExchange64")) {
        uint32_t olo = r32(a[0]), ohi = r32(a[0] + 4);
        if (olo == a[3] && ohi == a[4]) { w32(a[0], a[1]); w32(a[0] + 4, a[2]); }
        *eax = olo; cpu.g.r[2] = ohi;
    }
    else if (IS("SetFilePointerEx")) {
        int fd = fd_of(a[0]);
        int64_t dist = (int64_t)((uint64_t)a[1] | ((uint64_t)a[2] << 32));
        off_t pos = fd < 0 ? -1 : lseek(fd, (off_t)dist, (int)a[4]);
        if (pos < 0) *eax = fail(fd >= 0 && errno == EINVAL ? 131 : 25, 0);
        else {
            if (a[3]) { w32(a[3], (uint32_t)(uint64_t)pos); w32(a[3] + 4, (uint32_t)((uint64_t)pos >> 32)); }
            *eax = 1;
        }
    }
    else if (IS("FindFirstFileExA")) {
        char *slash; uint32_t h; char hp[700]; host_path(str(a[0]), hp, sizeof hp);
        h = newh(-1); slash = strrchr(hp, '/');
        if (!slash) { files[h] = 0; *eax = fail(2, BAD); return 1; }
        *slash = 0; snprintf(finds[h].dir, sizeof finds[h].dir, "%s", hp); snprintf(finds[h].pat, sizeof finds[h].pat, "%s", slash + 1);
        finds[h].d = opendir(hp);
        if (!finds[h].d || !find_next(h, a[2])) { if (finds[h].d) closedir(finds[h].d); finds[h].d = NULL; files[h] = 0; *eax = fail(2, BAD); return 1; }
        *eax = h;
    }
    else if (IS("FindFirstFileExW")) {
        char s[700], hp[700], *slash; uint32_t h, tmp_a = 0x1fc000u;
        narrow_to(a[0], s, sizeof s); host_path(s, hp, sizeof hp);
        h = newh(-1); slash = strrchr(hp, '/');
        if (!slash) { files[h] = 0; *eax = fail(2, BAD); return 1; }
        *slash = 0; snprintf(finds[h].dir, sizeof finds[h].dir, "%s", hp); snprintf(finds[h].pat, sizeof finds[h].pat, "%s", slash + 1);
        finds[h].d = opendir(hp);
        if (!finds[h].d || !find_next(h, tmp_a)) { if (finds[h].d) closedir(finds[h].d); finds[h].d = NULL; files[h] = 0; *eax = fail(2, BAD); return 1; }
        fill_find_data_w(a[2], tmp_a); *eax = h;
    }
    else if (IS("MoveFileExW")) {
        char s1[700], s2[700], h1[700], h2[700]; narrow_to(a[0], s1, sizeof s1);
        host_path(s1, h1, sizeof h1);
        if (!a[1]) *eax = unlink(h1) ? fail(2, 0) : 1;
        else { narrow_to(a[1], s2, sizeof s2); host_path(s2, h2, sizeof h2); *eax = rename(h1, h2) ? fail(2, 0) : 1; }
    }
    else if (IS("OutputDebugStringW")) *eax = 0;
    else if (IS("SystemTimeToTzSpecificLocalTime")) { memcpy(mem + (a[2] & MASK), mem + (a[1] & MASK), 16); *eax = 1; }
    else if (IS("GetProcessAffinityMask")) { if (a[1]) w32(a[1], 1); if (a[2]) w32(a[2], 1); *eax = 1; }
    else if (IS("SetProcessAffinityMask") || IS("SetThreadAffinityMask")) *eax = 1;
    else if (IS("GetNumaHighestNodeNumber")) { if (a[0]) w32(a[0], 0); *eax = 1; }
    else if (IS("HeapQueryInformation")) { *eax = fail(120, 0); }
    else if (IS("PathFindFileNameW")) {
        uint32_t p = a[0], last = a[0];
        while (p && m16(p)) { uint16_t c = m16(p); p += 2; if (c == '\\' || c == '/' || c == ':') last = p; }
        *eax = last;
    }
    else if (IS("CoTaskMemAlloc")) *eax = heap_alloc(a[0]);
    else if (IS("CoTaskMemFree")) { heap_free(a[0]); *eax = 0; }
    else if (IS("CoTaskMemRealloc")) {
        uint32_t old = a[0] ? r32(a[0] - 8) : 0;
        if (!a[0]) *eax = heap_alloc(a[1]);
        else if (!a[1]) { heap_free(a[0]); *eax = 0; }
        else if ((*eax = heap_alloc(a[1]))) { memcpy(mem + *eax, mem + a[0], old < a[1] ? old : a[1]); heap_free(a[0]); }
    }
    else if (IS("GetFileVersionInfoSizeW") || IS("GetFileVersionInfoW") || IS("VerQueryValueW")) *eax = fail(1813, 0);
    else if (IS("GetThreadTimes")) {
        int k;
        for (k = 1; k <= 4; k++) if (a[k]) { w32(a[k], 0); w32(a[k] + 4, 0); }
        *eax = 1;
    }
    else if (IS("GetThreadPriority")) *eax = 0;
    else if (IS("GetExitCodeThread")) { if (a[1]) w32(a[1], 0); *eax = 1; }
    else if (IS("GetDateFormatW") || IS("GetTimeFormatW")) *eax = fail(87, 0);
    else if (IS("EnumSystemLocalesW")) *eax = 1;
    else if (IS("SignalObjectAndWait")) *eax = 0;
    else if (IS("FreeLibraryAndExitThread")) { exited = (int)a[1]; *eax = 0; }
    else if (IS("CoCreateInstance") || IS("CLSIDFromProgID") || IS("ProgIDFromCLSID")) *eax = 0x80040154u; /* REGDB_E_CLASSNOTREG */
    else if (IS("CreatePipe")) {
        int pfd[2];
        if (pipe(pfd)) *eax = fail(8, 0);
        else { w32(a[0], newh(pfd[0])); w32(a[1], newh(pfd[1])); *eax = 1; }
    }
    else return 0;
#undef IS
    return 1;
}

/* the calls that are about modules; 0 when the name is an ordinary one */
static int module_api(const char *name, uint32_t sp, uint32_t ret) {
    uint32_t a0 = r32(sp + 4), a1 = r32(sp + 8), a2 = r32(sp + 12), a3 = r32(sp + 16), eax; int i;
    char wbuf[700];
#define IS(s) (!strncmp(name, "_" s "@", sizeof s + 1))
    if (IS("LoadLibraryA") || IS("LoadLibraryW") || IS("LoadLibraryExA") || IS("LoadLibraryExW") ||
        IS("GetModuleHandleA") || IS("GetModuleHandleW")) {
        int wide = IS("LoadLibraryW") || IS("LoadLibraryExW") || IS("GetModuleHandleW");
        int is_load = IS("LoadLibraryA") || IS("LoadLibraryW") || IS("LoadLibraryExA") || IS("LoadLibraryExW");
        int is_ex = IS("LoadLibraryExA") || IS("LoadLibraryExW");
        int is_mh = IS("GetModuleHandleA") || IS("GetModuleHandleW");
        const char *s = NULL, *b = NULL;
        if (a0) { if (wide) { narrow_to(a0, wbuf, sizeof wbuf); s = wbuf; } else s = str(a0); b = base_name(s); }
        i = s ? find_module(s) : me;
        if (i >= 0) eax = md[i].base;
        else if (is_mh && b && toupper((unsigned char)b[0]) == 'K') eax = K32;
        else if (b && (!strncasecmp(b, "ole32", 5) || !strncasecmp(b, "user32", 6) || !strncasecmp(b, "advapi32", 8) || !strncasecmp(b, "kernel32", 8) || !strncasecmp(b, "rpcrt4", 6) || !strncasecmp(b, "oleaut32", 8) || !strncasecmp(b, "imagehlp", 8))) eax = K32;
        else { eax = 0; lasterr = 126; }
        cpu.g.r[4] = sp + (is_ex ? 16u : 8u);
        if (is_load && i >= 0 && md[i].dll && !md[i].started && md[i].entry && !(is_ex && (a2 & 2u))) { start_dll_tree(i, ret, eax); return 1; }
    } else if (IS("GetProcAddress")) {
        i = module_of_handle(a0);
        if (a0 == K32) {                            /* only OLEAUT32's functions are asked for by number */
            const char *want = a1 >> 16 ? str(a1) : a1 == 2 ? "SysAllocString" : a1 == 6 ? "SysFreeString" : a1 == 200 ? "GetErrorInfo" : "?"; int k;
            eax = 0; for (k = 0; k < nhostfns; k++) if (!strcmp(hostfns[k].name, want)) eax = stub_for(want);
        }
        else eax = i < 0 ? 0 : export_of(i, a1 >> 16 ? str(a1) : NULL, a1);
        if (!eax) lasterr = 127;
        cpu.g.r[4] = sp + 12;
    } else if (IS("GetModuleHandleExW")) {
        if (a0 & 4u) {   /* GET_MODULE_HANDLE_EX_FLAG_FROM_ADDRESS */
            i = module_at(a1);
        } else if (a1) {
            narrow_to(a1, wbuf, sizeof wbuf);
            i = find_module(wbuf);
        } else {
            i = me;
        }
        if (i >= 0) { if (a2) w32(a2, md[i].base); eax = 1; }
        else { if (a2) w32(a2, 0); lasterr = 126; eax = 0; }
        cpu.g.r[4] = sp + 16;
    } else if (IS("GetModuleFileNameA") || IS("GetModuleFileNameW")) {
        char full[260]; size_t n;
        int wide = IS("GetModuleFileNameW");
        if ((i = module_of_handle(a0)) < 0) { eax = 0; lasterr = 126; }
        else {
            snprintf(full, sizeof full, "C:\\%s", modules[i].file);
            { char *q; for (q = full; *q; q++) if (*q == '/') *q = '\\'; }
            n = strlen(full);
            if (n >= a2) {
                if (a2) {
                    if (wide) { widen_to(a1, full, a2); }
                    else { memcpy(str(a1), full, a2 - 1); mem[(a1 + a2 - 1) & MASK] = 0; }
                }
                eax = a2;
            } else {
                if (wide) widen_to(a1, full, a2); else memcpy(str(a1), full, n + 1);
                eax = (uint32_t)n;
            }
        }
        cpu.g.r[4] = sp + 16;
    } else if (IS("CreateThread")) {
        uint32_t tid = 0, ptid = r32(sp + 24);
        eax = gt_spawn(a2, a3, &tid);
        if (ptid) w32(ptid, tid);
        cpu.g.r[4] = sp + 28;
    } else if (IS("SetEvent")) {
        if (a0 - EV_BASE < (uint32_t)gt_nev) gt_ev[a0 - EV_BASE].signaled = 1;
        gt_wake_all();
        eax = 1;
        cpu.g.r[4] = sp + 8;
    } else if (IS("ExitThread")) {
        if (gt_cur > 0) { gt_exit_cur(); return 1; }
        exited = (int)a0; eax = 0; cpu.g.r[4] = sp + 8;
    } else if (IS("SwitchToThread")) {
        gt_wake_all();
        { int i; for (i = 1; i < gt_nthr; i++) { int c = (gt_cur + i) % gt_nthr; if (gt_thr[c].used && gt_thr[c].state == 1) { cpu.g.r[0] = 1; cpu.g.r[4] = sp + 4; cpu.eip = ret; gt_switch(c); return 1; } } }
        eax = 0; cpu.g.r[4] = sp + 4;
    } else if (IS("WaitForSingleObject") || IS("WaitForSingleObjectEx") ||
               IS("WaitForMultipleObjects") || IS("WaitForMultipleObjectsEx")) {
        uint32_t res = 0, k;
        int is_multi = IS("WaitForMultipleObjects") || IS("WaitForMultipleObjectsEx");
        uint32_t pop_sz = IS("WaitForSingleObject") ? 12u : IS("WaitForSingleObjectEx") ? 16u : IS("WaitForMultipleObjects") ? 20u : 24u;
        uint32_t timeout = is_multi ? a3 : a1;
        gt_thr[gt_cur].wait_all = is_multi ? (a2 != 0) : 0;
        gt_thr[gt_cur].wait_n = is_multi ? (a0 > 16 ? 16 : a0) : 1;
        if (is_multi) for (k = 0; k < gt_thr[gt_cur].wait_n; k++) gt_thr[gt_cur].wait_handles[k] = r32(a1 + 4u * k);
        else gt_thr[gt_cur].wait_handles[0] = a0;
        gt_thr[gt_cur].wait_sp = sp; gt_thr[gt_cur].wait_ret = ret; gt_thr[gt_cur].wait_pop = pop_sz;
        if (gt_check_wait(gt_cur, &res)) {
            eax = res; cpu.g.r[4] = sp + pop_sz;
        } else if (timeout == 0) {
            eax = 0x102u; cpu.g.r[4] = sp + pop_sz; /* WAIT_TIMEOUT */
        } else {
            gt_thr[gt_cur].state = 2;
            gt_yield();
            return 1;
        }
    } else if (IS("LoadStringA")) {                             /* strings come from the module asked about */
        if ((i = module_of_handle(a0)) < 0) return 0;
        image_base = md[i].base; rsrc_rva = md[i].rsrc; return 0;
    } else if (IS("LoadStringW")) {
        i = module_of_handle(a0);
        eax = i < 0 ? fail(1814, 0) : load_string_w(i, a1, a2, a3);
        cpu.g.r[4] = sp + 20;
    } else if (IS("FindResourceA") || IS("FindResourceW")) {
        i = module_of_handle(a0);
        eax = i < 0 ? fail(1813, 0) : find_resource(i, a1, a2, IS("FindResourceW"));
        cpu.g.r[4] = sp + 16;
    } else if (IS("LoadResource")) {
        i = module_of_handle(a0);
        eax = (i < 0 || !a1) ? fail(6, 0) : md[i].base + r32(a1);
        cpu.g.r[4] = sp + 12;
    } else if (IS("SizeofResource")) {
        eax = a1 ? r32(a1 + 4) : fail(6, 0);
        cpu.g.r[4] = sp + 12;
    } else return 0;
#undef IS
    cpu.g.r[0] = eax; cpu.eip = ret; return 1;
}

/* Structured exception handling as Windows does it on x86: the frames hang from fs:[0], each {next, handler}, and the
 * handler is a cdecl function (record, frame, context, dispatcher). The C run-time's handlers do the rest: a handler
 * that takes the exception unwinds with RtlUnwind and jumps to its own code, so it never returns here. */
static const int CTXREG[8] = {0xb0, 0xac, 0xa8, 0xa4, 0xc4, 0xb4, 0xa0, 0x9c};   /* eax..edi in a CONTEXT */

static void call_handler(uint32_t sp, uint32_t rec, uint32_t frame, uint32_t ctx, uint32_t tramp) {
    cpu.g.r[4] = sp;
    push32(&cpu, ctx + 0x2d0); push32(&cpu, ctx); push32(&cpu, frame); push32(&cpu, rec); push32(&cpu, tramp);
    cpu.eip = r32(frame + 4); cpu.flags &= ~(uint32_t)DF;
}
static void unhandled(uint32_t rec) { die("the compiler raised Win32 exception %08x", (unsigned)r32(rec)); }

static void raise_exception(uint32_t sp) {
    uint32_t code = r32(sp + 4), flags = r32(sp + 8), n = r32(sp + 12), args = r32(sp + 16), ret = r32(sp);
    uint32_t rec = sp - 0x400, ctx = rec + 0x60, frame = r32(TEB); int k;
    if (n > 15) n = 15;
    memset(str(rec), 0, 0x3e0);
    w32(rec, code); w32(rec + 4, flags & 1); w32(rec + 12, ret); w32(rec + 16, args ? n : 0);
    for (k = 0; args && k < (int)n; k++) w32(rec + 20 + 4 * k, r32(args + 4 * (uint32_t)k));
    w32(ctx, 0x10007);
    for (k = 0; k < 8; k++) w32(ctx + CTXREG[k], cpu.g.r[k]);
    w32(ctx + 0xc4, sp + 20); w32(ctx + 0xb8, ret); w32(ctx + 0xc0, cpu.flags);
    if (frame == BAD) unhandled(rec);
    call_handler(rec - 0x20, rec, frame, ctx, SEH_TRAMP);
}

/* An access below 64 KB, as the exception Windows raises for it. The registers are those the recompiled code had stored
 * by then: the handler finds its own frame through fs:[0], and the stack above the record is left alone. */
static void raise_fault(uint32_t at, int writes) {
    uint32_t sp = (cpu.g.r[4] - 0x100) & ~3u;
    w32(sp, cpu.eip); w32(sp + 4, 0xc0000005u); w32(sp + 8, 0); w32(sp + 12, 2); w32(sp + 16, sp + 20);
    w32(sp + 20, (uint32_t)writes); w32(sp + 24, at);
    if (getenv("MSC7_TRACE")) fprintf(stderr, "access to %08x near %08x\n", (unsigned)at, (unsigned)cpu.eip);
    raise_exception(sp);
}
static void seh_returned(void) {
    uint32_t sp = cpu.g.r[4], rec = r32(sp), frame = r32(sp + 4), ctx = r32(sp + 8), verdict = cpu.g.r[0]; int k;
    if (verdict == 0) {                                         /* ExceptionContinueExecution */
        for (k = 0; k < 8; k++) cpu.g.r[k] = r32(ctx + CTXREG[k]);
        cpu.flags = r32(ctx + 0xc0); cpu.eip = r32(ctx + 0xb8); return;
    }
    frame = r32(frame);
    if (frame == BAD) unhandled(rec);
    call_handler(rec - 0x20, rec, frame, ctx, SEH_TRAMP);
}

/* The state of an unwind sits on the guest stack above the handler's arguments: target, value, return address, stack. */
static void unwind_step(uint32_t state, uint32_t rec, uint32_t ctx) {
    uint32_t target = r32(state), frame = r32(TEB);
    if (frame == target || frame == BAD) {
        cpu.g.r[0] = r32(state + 4); cpu.eip = r32(state + 8); cpu.g.r[4] = r32(state + 12) + 20; return;
    }
    call_handler(state, rec, frame, ctx, UNWIND_TRAMP);
}
static void rtl_unwind(uint32_t sp) {
    uint32_t target = r32(sp + 4), rec = r32(sp + 12), val = r32(sp + 16), ret = r32(sp);
    uint32_t ctx = sp - 0x400, state = ctx - 0x80;
    memset(str(ctx), 0, 0x3e0);
    if (!rec) { rec = state + 0x10; memset(str(rec), 0, 20); w32(rec, 0xc0000027u); }
    w32(rec + 4, r32(rec + 4) | (target ? 2u : 6u));            /* EXCEPTION_UNWINDING, and EXIT_UNWIND to the top */
    w32(state, target ? target : BAD); w32(state + 4, val); w32(state + 8, ret); w32(state + 12, sp);
    unwind_step(state, rec, ctx);
}
static void unwind_returned(void) {
    uint32_t sp = cpu.g.r[4], rec = r32(sp), frame = r32(sp + 4), ctx = r32(sp + 8);
    w32(TEB, r32(frame));
    unwind_step(sp + 16, rec, ctx);
}

static double mono_ms(void) {
#ifdef _WIN32
    return 0.0;
#else
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1e-6;
#endif
}

static double t_prep_pe_ms, t_prep_uc_ms;

static void prepare_modules(const char *program, int preinit_uc) {
    int i;
    double t0 = mono_ms();
    if (!(mem = calloc((size_t)SIZE + 4096, 1))) die("out of memory");
    mem = (uint8_t *)(((uintptr_t)mem + 4095) & ~(uintptr_t)4095);
    cpu.mem = mem;                       /* r32 reads through it, from here on */
    for (me = 0; me < nmodules; me++) if (is_program(me) && find_name(me, program)) break;
    if (me == nmodules) die("%s was not built into this program", program);
    for (i = 0; i < nmodules; i++) if (i == me || !is_program(i)) map_module(i);
    for (i = 0; i < nmodules; i++) if (md[i].size) bind_module(i);
    std_layout = 1; host_new_case = 1; host_keep_case = 1; image_base = md[me].base; rsrc_rva = md[me].rsrc;
    snprintf(str(MODN), 0x1000, "C:\\%s", modules[me].file);
    { char *q; for (q = str(MODN); *q; q++) if (*q == '/') *q = '\\'; }
    w32(TEB, BAD); w32(TEB + 0x18, TEB); w32(TEB + 4, STACK); w32(TEB + 8, STACK - 0x100000);
    /* Initialize static TLS (data directory 9) for all loaded modules so fs:[0x2c] works (VC7.1/VC8 cl.exe, VC11 cl.exe + c2.dll). */
    {   uint32_t arr = take(MAXMOD * 4, 4), nslot = 0; int m;
        for (m = 0; m < nmodules; m++) {
            uint32_t b, lfa, tls_rva;
            if (!md[m].size) continue;
            b = md[m].base; lfa = r32(b + 0x3c); tls_rva = r32(b + lfa + 24 + 96 + 8 * 9);
            if (!tls_rva) continue;
            {   uint32_t dir = b + tls_rva, tstart = r32(dir), tend = r32(dir + 4), tidx = r32(dir + 8), zfill = r32(dir + 16);
                uint32_t raw = tend > tstart ? tend - tstart : 0, sz = raw + zfill;
                uint32_t blk = take((sz ? sz + 15u : 16u) & ~15u, 16);
                if (nslot >= MAXMOD) die("too many TLS modules");
                if (raw && tstart >= b && tend <= b + md[m].size) memcpy(mem + blk, mem + tstart, raw);
                gt_tls_mods[nslot].base = b; gt_tls_mods[nslot].raw_src = tstart;
                gt_tls_mods[nslot].raw_sz = (raw && tstart >= b && tend <= b + md[m].size) ? raw : 0;
                gt_tls_mods[nslot].tot_sz = sz;
                if (tidx) w32(tidx, nslot);
                w32(arr + 4 * nslot, blk);
                nslot++;
            }
        }
        if (nslot) w32(TEB + 0x2c, arr);
        gt_tls_arr_main = arr; gt_tls_slots = (int)nslot; gt_init_main();
    }
    files[1] = 1; files[2] = 2; files[3] = 3;
    t_prep_pe_ms = mono_ms() - t0;
    if (preinit_uc && !uc) {
        double tu0 = mono_ms();
        start_unicorn();
        t_prep_uc_ms = mono_ms() - tu0;
    }
}

static int exec_modules(const char *cmdline, const char *hex) {
    int stats = getenv("STATS") != NULL, interp_only = getenv("MSC7_INTERP") != NULL, trace = getenv("MSC7_TRACE") != NULL;
    int profiling = getenv("MSC7_PROFILE") != NULL, timing = getenv("ANACHRON_TIMING") != NULL;
    int allow_chain = !interp_only && !profiling;
    unsigned long long native = 0, fallback = 0; int *profiled;
    uint32_t came[8] = {0}; unsigned ncame = 0;                 /* the last places it ran, for the message when it goes wrong */
    static const char defenv[] = "PATH=C:\\BIN\0INCLUDE=C:\\INCLUDE\0LIB=C:\\LIB\0TMP=D:\\\0";
    double t_exec0 = timing ? mono_ms() : 0.0, t_entry = t_exec0, t_uc_lazy = 0.0;
    int hit_entry = 0;
    uint32_t last_base = 0, last_size = 0;
    int (*last_hot)(void *) = NULL, (*last_cold)(void *) = NULL;
    snprintf(str(CMD), 0x1000, "%s", cmdline);
    if (hex) env_from_hex(hex, mem + ENVA, 0xffff); else memcpy(mem + ENVA, defenv, sizeof defenv);
    cpu.g.r[4] = STACK - 16; cpu.eip = md[me].entry; cpu.flags = 0x202;
    /* Start the main EXE's static DLL imports and their transitive dependencies (last started runs first). */
    start_dll_tree(me, cpu.eip, 0);
    fault_guard(mem, FAULT_LOW);
    if (__builtin_setjmp(fault_jmp)) raise_fault(fault_at, fault_write);
    while (exited < 0) {
        if (timing && !hit_entry && cpu.eip == md[me].entry) { t_entry = mono_ms(); hit_entry = 1; }
        if (!interp_only && (uint32_t)(cpu.eip - last_base) < last_size) {
            came[ncame++ & 7] = cpu.eip;
            if (last_hot(&cpu) || last_cold(&cpu)) { native++; continue; }
            if (profiling) note_interpreted(cpu.eip);
            if (timing && !uc) { double u0 = mono_ms(); start_unicorn(); t_uc_lazy = mono_ms() - u0; }
            fallback += interpret_one(allow_chain);
            continue;
        }
        if (cpu.eip >= STUB) {
            uint32_t sp = cpu.g.r[4], ret, pop; const char *fn, *at; int k;
            if (cpu.eip == SEH_TRAMP) { seh_returned(); continue; }
            if (cpu.eip == UNWIND_TRAMP) { unwind_returned(); continue; }
            if (cpu.eip == GT_TRAMP) { gt_exit_cur(); continue; }
            if (cpu.eip == TRAMP) { if (!npend) die("stray DllMain return"); npend--; cpu.eip = pend[npend].ret; cpu.g.r[0] = pend[npend].val; continue; }
            k = (int)((cpu.eip - STUB) / 4);
            if (k >= nstubs) {
                for (k = 0; k < 8; k++) fprintf(stderr, "msc7: before that %08x\n", (unsigned)came[(ncame + k) & 7]);
                for (k = 0; k < 8; k++) fprintf(stderr, "msc7: register %d %08x\n", k, (unsigned)cpu.g.r[k]);
                for (k = 0; k < 8; k++) fprintf(stderr, "msc7: stack %08x\n", (unsigned)r32(sp + 4 * (uint32_t)k));
                die("jump to unknown address %08x", (unsigned)cpu.eip);
            }
            ret = r32(sp); fn = stubs[k];
            if (fn[0] == '?') die("unimplemented import %s", fn + 1);
            pop = (at = strchr(fn, '@')) ? (uint32_t)atoi(at + 1) : 0;
            if (trace) fprintf(stderr, "call %s from %08x\n", fn, (unsigned)ret);
            if (!strncmp(fn, "_RaiseException@", 16)) { raise_exception(sp); continue; }
            if (!strncmp(fn, "_RtlUnwind@", 11)) { rtl_unwind(sp); continue; }
            if (module_api(fn, sp, ret)) continue;
            if (!strncmp(fn, "_CreateProcessA@", 16) && !r32(sp + 28)) w32(sp + 28, ENVA);   /* no block: the child gets ours */
            {   uint32_t a[10]; int j;
                for (j = 0; j < 10; j++) a[j] = r32(sp + 4 + 4 * (uint32_t)j);
                if (!runtime_api(fn, a, &cpu.g.r[0])) cpu.g.r[0] = api(fn, sp);
                else if (trace) fprintf(stderr, "  -> %s(%x,%x,%x,%x) = %x (err=%u)\n", fn, a[0], a[1], a[2], a[3], cpu.g.r[0], lasterr);
            } cpu.g.r[4] = sp + 4 + pop; cpu.eip = ret;
        } else {
            int m = module_at(cpu.eip);
            came[ncame++ & 7] = cpu.eip;
            if (m >= 0) {
                last_base = md[m].base; last_size = md[m].size;
                last_hot = modules[m].hot; last_cold = modules[m].cold;
            }
            if (!interp_only && m >= 0 && (last_hot(&cpu) || last_cold(&cpu))) native++;
            else {
                if (profiling && m >= 0) note_interpreted(cpu.eip);
                if (timing && !uc) { double u0 = mono_ms(); start_unicorn(); t_uc_lazy = mono_ms() - u0; }
                fallback += interpret_one(allow_chain);
            }
        }
    }
    unmap_all();
    if (profiling && (profiled = calloc((size_t)nmodules, sizeof *profiled))) {
        const char *dir = getenv("MSC7_PROFILE"); size_t k;
        for (k = 0; dir && k < nseen; k++) {
            char path[900], nm[64]; FILE *f; int m = module_at(seen_addr[k]);
            if (m < 0) continue;
            snprintf(nm, sizeof nm, "%s", base_name(modules[m].file)); if (strchr(nm, '.')) *strchr(nm, '.') = 0;
            snprintf(path, sizeof path, "%s/%s.addr", dir, nm);
            if ((f = fopen(path, "a"))) { fprintf(f, "%x\n", (unsigned)seen_addr[k]); fclose(f); }
        }
        free(profiled);
    }
    if (stats) fprintf(stderr, "%s: native %llu, interpreted %llu\n", modules[me].file, native, fallback);
    if (timing) {
        double t_end = mono_ms();
        fprintf(stderr, "timing(ms): prep_pe=%.2f prep_uc=%.2f lazy_uc=%.2f dllmain=%.2f compile=%.2f exec_total=%.2f\n",
                t_prep_pe_ms, t_prep_uc_ms, t_uc_lazy, hit_entry ? (t_entry - t_exec0) : 0.0,
                hit_entry ? (t_end - t_entry) : (t_end - t_exec0), t_end - t_exec0);
    }
    return exited & 0xff;
}

static int run_modules(const char *program, const char *cmdline) {
    prepare_modules(program, 0);
    return exec_modules(cmdline, getenv("HOSTENV"));
}

#ifndef _WIN32
static void buf_append(uint8_t **buf, size_t *len, size_t *cap, const uint8_t *src, size_t n) {
    if (*len + n > *cap) {
        size_t nc = *cap ? *cap * 2 : 4096;
        while (nc < *len + n) nc *= 2;
        *buf = realloc(*buf, nc);
        if (!*buf) die("out of memory");
        *cap = nc;
    }
    memcpy(*buf + *len, src, n);
    *len += n;
}

/* Persistent COW fork-server worker mode (--worker / ANACHRON_WORKER=1).
 * Parent maps/relocates/binds all PE modules and pre-initializes Unicorn ONCE, then forks a clean
 * child per request before DllMain so per-compile cwd/HOSTENV/argv/handles are 100% isolated.
 * Protocol (stdin -> stdout):
 *   Parent emits: READY\n
 *   Request:      RUN\t<cwd|->\t<hostenv_hex|->\t<out_path|->\t<err_path|->\t<cmdline>\n
 *                 QUIT\n  (or EOF to exit cleanly)
 *   Reply:        DONE\t<rc>\t<out_bytes>\t<err_bytes>\n<raw_out><raw_err> */
static int run_modules_worker(const char *program) {
    static char line[65536], full_cmd[65536];
    int proto_fd;
    FILE *proto_out;
    signal(SIGPIPE, SIG_IGN);
    prepare_modules(program, !getenv("ANACHRON_LAZY_UC"));
    proto_fd = dup(1);
    if (proto_fd < 0) die("dup failed");
    fcntl(proto_fd, F_SETFD, FD_CLOEXEC);
    proto_out = fdopen(proto_fd, "wb");
    if (!proto_out) die("fdopen failed");
    fputs("READY\n", proto_out);
    fflush(proto_out);
    while (fgets(line, sizeof line, stdin)) {
        size_t llen = strlen(line);
        char *f[6], *p = line;
        int nf = 0, out_pipe[2] = {-1, -1}, err_pipe[2] = {-1, -1};
        int cap_out, cap_err;
        pid_t pid;
        while (llen && (line[llen - 1] == '\n' || line[llen - 1] == '\r')) line[--llen] = 0;
        if (!llen) continue;
        if (!strcmp(line, "QUIT")) break;
        f[nf++] = p;
        while (nf < 6 && (p = strchr(p, '\t'))) { *p++ = 0; f[nf++] = p; }
        if (nf != 6 || strcmp(f[0], "RUN") != 0) {
            fprintf(proto_out, "ERR\tbad_request\n");
            fflush(proto_out);
            continue;
        }
        {   const char *cwd = f[1], *envhex = strcmp(f[2], "-") ? f[2] : NULL;
            const char *out_path = f[3], *err_path = f[4], *cmdline = f[5];
            cap_out = !strcmp(out_path, "-");
            cap_err = !strcmp(err_path, "-");
            if (cap_out && pipe(out_pipe) != 0) die("pipe failed");
            if (cap_err && pipe(err_pipe) != 0) { if (cap_out) { close(out_pipe[0]); close(out_pipe[1]); } die("pipe failed"); }
            if ((cmdline[0] == 'C' || cmdline[0] == 'c') && cmdline[1] == ':' && cmdline[2] == '\\')
                snprintf(full_cmd, sizeof full_cmd, "%s", cmdline);
            else
                snprintf(full_cmd, sizeof full_cmd, "%s %s", str(MODN), cmdline);
            fflush(NULL);
            pid = fork();
            if (pid < 0) {
                if (cap_out) { close(out_pipe[0]); close(out_pipe[1]); }
                if (cap_err) { close(err_pipe[0]); close(err_pipe[1]); }
                fprintf(proto_out, "ERR\tfork_failed\n");
                fflush(proto_out);
                continue;
            }
            if (pid == 0) {
                int fd;
                signal(SIGPIPE, SIG_DFL);
                close(proto_fd);
                fd = open("/dev/null", O_RDONLY);
                if (fd >= 0) { dup2(fd, 0); if (fd > 0) close(fd); }
                if (cap_out) { dup2(out_pipe[1], 1); close(out_pipe[0]); close(out_pipe[1]); }
                else {
                    fd = open(out_path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
                    if (fd < 0) _exit(252);
                    dup2(fd, 1); if (fd > 1) close(fd);
                }
                if (cap_err) { dup2(err_pipe[1], 2); close(err_pipe[0]); close(err_pipe[1]); }
                else {
                    fd = open(err_path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
                    if (fd < 0) _exit(253);
                    dup2(fd, 2); if (fd > 2) close(fd);
                }
                if (cwd[0] && strcmp(cwd, "-") != 0 && chdir(cwd) != 0) _exit(251);
                {   int rc = exec_modules(full_cmd, envhex ? envhex : getenv("HOSTENV"));
                    fflush(NULL);
                    _exit(rc & 0xff);
                }
            }
            /* Parent: drain pipes concurrently, reap child, send framed response. */
            if (cap_out) close(out_pipe[1]);
            if (cap_err) close(err_pipe[1]);
            {   uint8_t *obuf = NULL, *ebuf = NULL, tmp[8192];
                size_t olen = 0, ocap = 0, elen = 0, ecap = 0;
                int open_fds = (cap_out ? 1 : 0) + (cap_err ? 1 : 0);
                int status = 0, rc;
                while (open_fds > 0) {
                    struct pollfd pfds[2];
                    int np = 0, oi = -1, ei = -1, pr;
                    if (cap_out && out_pipe[0] >= 0) { oi = np; pfds[np].fd = out_pipe[0]; pfds[np].events = POLLIN; np++; }
                    if (cap_err && err_pipe[0] >= 0) { ei = np; pfds[np].fd = err_pipe[0]; pfds[np].events = POLLIN; np++; }
                    pr = poll(pfds, (nfds_t)np, -1);
                    if (pr < 0) { if (errno == EINTR) continue; break; }
                    if (oi >= 0 && (pfds[oi].revents & (POLLIN | POLLHUP | POLLERR))) {
                        ssize_t r = read(out_pipe[0], tmp, sizeof tmp);
                        if (r > 0) buf_append(&obuf, &olen, &ocap, tmp, (size_t)r);
                        else { close(out_pipe[0]); out_pipe[0] = -1; open_fds--; }
                    }
                    if (ei >= 0 && (pfds[ei].revents & (POLLIN | POLLHUP | POLLERR))) {
                        ssize_t r = read(err_pipe[0], tmp, sizeof tmp);
                        if (r > 0) buf_append(&ebuf, &elen, &ecap, tmp, (size_t)r);
                        else { close(err_pipe[0]); err_pipe[0] = -1; open_fds--; }
                    }
                }
                if (out_pipe[0] >= 0) close(out_pipe[0]);
                if (err_pipe[0] >= 0) close(err_pipe[0]);
                while (waitpid(pid, &status, 0) < 0 && errno == EINTR) ;
                rc = WIFEXITED(status) ? WEXITSTATUS(status) : (WIFSIGNALED(status) ? 128 + WTERMSIG(status) : 250);
                fprintf(proto_out, "DONE\t%d\t%zu\t%zu\n", rc, olen, elen);
                if (olen) fwrite(obuf, 1, olen, proto_out);
                if (elen) fwrite(ebuf, 1, elen, proto_out);
                fflush(proto_out);
                free(obuf); free(ebuf);
            }
        }
    }
    fclose(proto_out);
    return 0;
}
#endif
