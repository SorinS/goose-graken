/* Graken's own file (Apache License 2.0; see NOTICE).
 *
 * native.c: the processor's half of the silicon check of DeepMind's AArch64 model, on macOS on
 * Apple silicon and on Linux on arm64.
 *
 * Runs every instruction of forms.h and sve.h on this processor, CASES times each, on random
 * inputs: the vector registers v0-v7 (at a vector length of 128 bits, the SVE registers z0-z7),
 * the general-purpose registers x0-x7, NZCV and FPSR, and for SVE forms the predicate registers
 * p0-p7 and FFR too. Each instruction is the 32-bit word the C compiler's assembler made of its
 * text, patched into a copy of a small stub in a page of its own; the stub loads the inputs,
 * executes the word and stores the same registers back. The records go to OUT (or standard
 * output) for SiliconEval.lean, which runs the same words on the same inputs in the model and
 * compares:
 *
 *   header   "DMCHECK2", u32 forms, u32 cases, u32 SVE vector length in bytes (0: no SVE), u32 0
 *   a form   u32 word, u32 flags, u32 family length, u32 feature length, u32 text length,
 *            family, feature, text, u32 n, then n cases: the inputs and the outputs, 240 bytes
 *            each: v0-v7 (16 bytes each, little-endian, byte 0 is bits 7..0), x0-x7 (8 bytes
 *            each), NZCV (8 bytes, as MRS reads it), FPSR (8 bytes), p0-p7 (2 bytes each, bit 0
 *            is element 0's), FFR (2 bytes), 14 zero bytes; zeros in p0-p7 and FFR for forms
 *            without SVE state
 *   flags    1 SVE: the stub sets and reads p0-p7 and FFR, and the model compares them
 *            2 outside the model: an X line of sve.h, which the model is not expected to decode
 *            4 not run: the processor lacks the form's feature, or SVE at 128 bits (n is 0)
 *            8 not run: the processor refused the word, SIGILL (n is 0)
 *
 * All little-endian. A form's feature (its second field) is looked up in what the operating
 * system says the processor has: sysctl hw.optional.* on macOS, getauxval(AT_HWCAP, AT_HWCAP2)
 * on Linux. SVE forms run only at a vector length of 128 bits, which Linux is asked for
 * (PR_SVE_SET_VL) when it is another. FFR can only be written with a monotonic value (ones from
 * element 0, then zeros; WRFFR is UNPREDICTABLE otherwise), so the inputs give it one, and give
 * one to p7 too, which the WRFFR form reads.
 *
 * Build: clang -O2 -mcpu=apple-m1 -o native native.c on macOS (MAP_JIT,
 * pthread_jit_write_protect_np and sys_icache_invalidate are Apple's); cc -O2 -o native native.c
 * on Linux (mmap, mprotect, __builtin___clear_cache). The instructions' extensions are enabled
 * for the assembler in the assembly itself, never for the C code.
 *
 *   native CASES SEED [OUT]
 */
#if defined(__linux__)
#define _GNU_SOURCE
#endif
#include <setjmp.h>
#include <signal.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#if defined(__APPLE__) && defined(__aarch64__)
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#include <sys/sysctl.h>
#define SYM(name) "_" #name
#define CONST_SECTION ".section __TEXT,__const\n"
#elif defined(__linux__) && defined(__aarch64__)
#include <sys/auxv.h>
#include <sys/prctl.h>
#ifndef PR_SVE_SET_VL
#define PR_SVE_SET_VL 50
#define PR_SVE_GET_VL 51
#define PR_SVE_VL_LEN_MASK 0xffff
#endif
#define SYM(name) #name
#define CONST_SECTION ".section .rodata\n"
#else
#error "native.c: macOS on Apple silicon, or Linux on arm64"
#endif

struct regs {
    uint8_t v[8][16];
    uint64_t x[8];
    uint64_t nzcv;
    uint64_t fpsr;
    uint16_t p[8];
    uint16_t ffr;
    uint8_t pad[14];
};
_Static_assert(sizeof(struct regs) == 240, "the record layout");
_Static_assert(offsetof(struct regs, p) == 208, "the stubs' offsets");

enum { FLAG_SVE = 1, FLAG_OUTSIDE = 2, FLAG_NOFEATURE = 4, FLAG_REFUSED = 8 };

/* The extensions the forms use, for the assembler only (GNU as and clang's integrated assembler
 * know these names). */
#define EXTENSIONS                                                                                 \
    ".arch_extension crc\n.arch_extension aes\n.arch_extension sha2\n.arch_extension sha3\n"      \
    ".arch_extension dotprod\n.arch_extension sve\n.arch_extension sve2\n"                        \
    ".arch_extension sve2-aes\n.arch_extension sve2-bitperm\n.arch_extension sve2-sha3\n"         \
    ".arch_extension i8mm\n.arch_extension bf16\n"

/* The words of forms.h and sve.h, in their order, assembled by the compiler's assembler. */
#define F(fam, feat, text) text "\n"
#define X(fam, feat, text) text "\n"
__asm__(EXTENSIONS CONST_SECTION ".p2align 2\n"
        ".globl " SYM(dm_words) "\n" SYM(dm_words) ":\n"
#include "forms.h"
#include "sve.h"
        ".globl " SYM(dm_words_end) "\n" SYM(dm_words_end) ":\n"
        ".text\n");
#undef F
#undef X
extern const uint32_t dm_words[], dm_words_end[];

#define F(fam, feat, text) {#fam, #feat, text, 0},
#define X(fam, feat, text) {#fam, #feat, text, FLAG_OUTSIDE},
static const struct {
    const char *family, *feature, *text;
    uint32_t flags;
} forms[] = {
#include "forms.h"
#include "sve.h"
};
#undef F
#undef X
#define NFORMS (sizeof forms / sizeof forms[0])

/* The stubs: x0 points at the inputs, x1 at the outputs. They use x8, x16 and x17 besides the
 * registers they load, touch neither x18 nor v8-v15, and have no PC-relative instruction, so a
 * copy runs anywhere. The NOP at the slot is replaced by the word under test. dm_stub is for the
 * forms without SVE state; dm_sve_stub also loads FFR (through p0, before p0 is loaded) and
 * p0-p7, and stores them, at offsets scaled by the predicate length: 2 bytes at a vector length
 * of 128 bits, the only one it runs at. */
#define STUB_LOAD                                                                                  \
    "  ldp q0, q1, [x16, #0]\n"                                                                    \
    "  ldp q2, q3, [x16, #32]\n"                                                                   \
    "  ldp q4, q5, [x16, #64]\n"                                                                   \
    "  ldp q6, q7, [x16, #96]\n"                                                                   \
    "  ldr x8, [x16, #192]\n"                                                                      \
    "  msr nzcv, x8\n"                                                                             \
    "  ldr x8, [x16, #200]\n"                                                                      \
    "  msr fpsr, x8\n"                                                                             \
    "  ldp x0, x1, [x16, #128]\n"                                                                  \
    "  ldp x2, x3, [x16, #144]\n"                                                                  \
    "  ldp x4, x5, [x16, #160]\n"                                                                  \
    "  ldp x6, x7, [x16, #176]\n"
#define STUB_STORE                                                                                 \
    "  stp q0, q1, [x17, #0]\n"                                                                    \
    "  stp q2, q3, [x17, #32]\n"                                                                   \
    "  stp q4, q5, [x17, #64]\n"                                                                   \
    "  stp q6, q7, [x17, #96]\n"                                                                   \
    "  stp x0, x1, [x17, #128]\n"                                                                  \
    "  stp x2, x3, [x17, #144]\n"                                                                  \
    "  stp x4, x5, [x17, #160]\n"                                                                  \
    "  stp x6, x7, [x17, #176]\n"                                                                  \
    "  mrs x8, nzcv\n"                                                                             \
    "  str x8, [x17, #192]\n"                                                                      \
    "  mrs x8, fpsr\n"                                                                             \
    "  str x8, [x17, #200]\n"
__asm__(EXTENSIONS ".text\n"
        ".p2align 2\n"
        ".globl " SYM(dm_stub) "\n" SYM(dm_stub) ":\n"
        "  mov x16, x0\n"
        "  mov x17, x1\n"
        STUB_LOAD
        ".globl " SYM(dm_stub_slot) "\n" SYM(dm_stub_slot) ":\n"
        "  nop\n"
        STUB_STORE
        "  ret\n"
        ".globl " SYM(dm_stub_end) "\n" SYM(dm_stub_end) ":\n"
        ".p2align 4\n"
        ".globl " SYM(dm_sve_stub) "\n" SYM(dm_sve_stub) ":\n"
        "  mov x16, x0\n"
        "  mov x17, x1\n"
        "  add x8, x16, #208\n"
        "  ldr p0, [x8, #8, mul vl]\n"
        "  wrffr p0.b\n"
        "  ldr p0, [x8, #0, mul vl]\n"
        "  ldr p1, [x8, #1, mul vl]\n"
        "  ldr p2, [x8, #2, mul vl]\n"
        "  ldr p3, [x8, #3, mul vl]\n"
        "  ldr p4, [x8, #4, mul vl]\n"
        "  ldr p5, [x8, #5, mul vl]\n"
        "  ldr p6, [x8, #6, mul vl]\n"
        "  ldr p7, [x8, #7, mul vl]\n"
        STUB_LOAD
        ".globl " SYM(dm_sve_stub_slot) "\n" SYM(dm_sve_stub_slot) ":\n"
        "  nop\n"
        STUB_STORE
        "  add x8, x17, #208\n"
        "  str p0, [x8, #0, mul vl]\n"
        "  str p1, [x8, #1, mul vl]\n"
        "  str p2, [x8, #2, mul vl]\n"
        "  str p3, [x8, #3, mul vl]\n"
        "  str p4, [x8, #4, mul vl]\n"
        "  str p5, [x8, #5, mul vl]\n"
        "  str p6, [x8, #6, mul vl]\n"
        "  str p7, [x8, #7, mul vl]\n"
        "  rdffr p0.b\n"
        "  str p0, [x8, #8, mul vl]\n"
        "  ret\n"
        ".globl " SYM(dm_sve_stub_end) "\n" SYM(dm_sve_stub_end) ":\n");
extern const char dm_stub[], dm_stub_slot[], dm_stub_end[];
extern const char dm_sve_stub[], dm_sve_stub_slot[], dm_sve_stub_end[];

/* The page the stubs are copied into: dm_stub at offset 0, dm_sve_stub at SVE_OFF. */
#define JIT_LEN 16384
#define SVE_OFF 8192
static uint32_t *jit;

#if defined(__APPLE__)
static int jit_map(void) {
    void *p = mmap(NULL, JIT_LEN, PROT_READ | PROT_WRITE | PROT_EXEC,
                   MAP_PRIVATE | MAP_ANON | MAP_JIT, -1, 0);
    if (p == MAP_FAILED) return 0;
    jit = p;
    return 1;
}
static void jit_writable(int on) { pthread_jit_write_protect_np(!on); }
static void jit_flush(void *p, size_t n) { sys_icache_invalidate(p, n); }
#else
static int jit_map(void) {
    void *p = mmap(NULL, JIT_LEN, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (p == MAP_FAILED) return 0;
    jit = p;
    return 1;
}
/* Never writable and executable at once: read-write to patch, then read-execute. */
static void jit_writable(int on) {
    if (mprotect(jit, JIT_LEN, on ? PROT_READ | PROT_WRITE : PROT_READ | PROT_EXEC) != 0) {
        perror("native: mprotect");
        exit(1);
    }
}
static void jit_flush(void *p, size_t n) { __builtin___clear_cache((char *)p, (char *)p + n); }
#endif

static void install(size_t off, const char *start, const char *end) {
    jit_writable(1);
    memcpy((char *)jit + off, start, (size_t)(end - start));
    jit_writable(0);
    jit_flush((char *)jit + off, (size_t)(end - start));
}

static void patch(size_t index, uint32_t word) {
    jit_writable(1);
    jit[index] = word;
    jit_writable(0);
    jit_flush(&jit[index], 4);
}

typedef void (*stub_fn)(const struct regs *, struct regs *);
static stub_fn stub_at(size_t off) { return (stub_fn)(void *)((char *)jit + off); }

/* Runs the stub once with SIGILL caught: 0 if the processor refused the word. */
static sigjmp_buf ill_env;
static void on_ill(int sig) {
    (void)sig;
    siglongjmp(ill_env, 1);
}
static int run_probe(stub_fn f, const struct regs *in, struct regs *out) {
    struct sigaction sa, old;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = on_ill;
    sigemptyset(&sa.sa_mask);
    sigaction(SIGILL, &sa, &old);
    int ok = 0;
    if (sigsetjmp(ill_env, 1) == 0) {
        f(in, out);
        ok = 1;
    }
    sigaction(SIGILL, &old, NULL);
    return ok;
}

/* Whether the processor has a form's feature, as the operating system says. */
static int have(const char *f) {
    if (!strcmp(f, "base") || !strcmp(f, "fp") || !strcmp(f, "asimd")) return 1;
#if defined(__APPLE__)
    static const struct {
        const char *f, *key;
    } keys[] = {
        {"aes", "hw.optional.arm.FEAT_AES"},       {"pmull", "hw.optional.arm.FEAT_PMULL"},
        {"sha1", "hw.optional.arm.FEAT_SHA1"},     {"sha2", "hw.optional.arm.FEAT_SHA256"},
        {"sha512", "hw.optional.arm.FEAT_SHA512"}, {"sha3", "hw.optional.arm.FEAT_SHA3"},
        {"crc32", "hw.optional.armv8_crc32"},      {"dotprod", "hw.optional.arm.FEAT_DotProd"},
        {"i8mm", "hw.optional.arm.FEAT_I8MM"},     {"bf16", "hw.optional.arm.FEAT_BF16"},
    };
    for (size_t i = 0; i < sizeof keys / sizeof keys[0]; i++) {
        if (strcmp(f, keys[i].f) != 0) continue;
        int v = 0;
        size_t n = sizeof v;
        return sysctlbyname(keys[i].key, &v, &n, NULL, 0) == 0 && v != 0;
    }
    return 0; /* SVE and the rest: no Apple processor has them */
#else
    /* The bits of Linux's <asm/hwcap.h>, written here so that an older header hides none. */
    static const struct {
        const char *f;
        int hwcap2;
        unsigned long bit;
    } bits[] = {
        {"aes", 0, 1ul << 3},        {"pmull", 0, 1ul << 4},     {"sha1", 0, 1ul << 5},
        {"sha2", 0, 1ul << 6},       {"crc32", 0, 1ul << 7},     {"sha3", 0, 1ul << 17},
        {"dotprod", 0, 1ul << 20},   {"sha512", 0, 1ul << 21},   {"sve", 0, 1ul << 22},
        {"sve2", 1, 1ul << 1},       {"sveaes", 1, 1ul << 2},    {"svepmull", 1, 1ul << 3},
        {"svebitperm", 1, 1ul << 4}, {"svesha3", 1, 1ul << 5},   {"svei8mm", 1, 1ul << 9},
        {"svebf16", 1, 1ul << 12},   {"i8mm", 1, 1ul << 13},     {"bf16", 1, 1ul << 14},
    };
    unsigned long h1 = getauxval(AT_HWCAP), h2 = getauxval(AT_HWCAP2);
    for (size_t i = 0; i < sizeof bits / sizeof bits[0]; i++)
        if (!strcmp(f, bits[i].f)) return ((bits[i].hwcap2 ? h2 : h1) & bits[i].bit) != 0;
    return 0;
#endif
}

/* The SVE vector length in bytes, after asking Linux for 16 if it was another; 0 without SVE. */
static unsigned sve_vl(void) {
    if (!have("sve")) return 0;
#if defined(__linux__)
    int vl = prctl(PR_SVE_GET_VL);
    if (vl >= 0 && (vl & PR_SVE_VL_LEN_MASK) != 16) prctl(PR_SVE_SET_VL, 16);
    uint64_t bytes;
    __asm__ volatile(".arch_extension sve\n  rdvl %0, #1" : "=r"(bytes));
    return (unsigned)bytes;
#else
    return 0;
#endif
}

/* splitmix64 */
static uint64_t rng;
static uint64_t next(void) {
    uint64_t z = (rng += 0x9e3779b97f4a7c15ull);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
    return z ^ (z >> 31);
}

static const uint64_t special64[] = {
    0, ~0ull, 1, 2, 0x8000000000000000ull, 0x7fffffffffffffffull, 0xffffffffull, 0x80000000ull,
    0x7fffffffull, 0x100000000ull, 0xffffffff00000000ull, 0x8080808080808080ull,
    0x7f7f7f7f7f7f7f7full, 0x8000800080008000ull, 0x7fff7fff7fff7fffull, 0x0101010101010101ull,
};
/* binary64: zeros, infinities, quiet and signalling NaNs, subnormals, the normal range's ends,
 * halves (ties for rounding), and the bounds of the integer conversions */
static const uint64_t specialF64[] = {
    0x0000000000000000ull, 0x8000000000000000ull, 0x7ff0000000000000ull, 0xfff0000000000000ull,
    0x7ff8000000000000ull, 0xfff8000000000001ull, 0x7ff0000000000001ull, 0x7ff4000000000abcull,
    0x0000000000000001ull, 0x800fffffffffffffull, 0x0010000000000000ull, 0x7fefffffffffffffull,
    0x3fe0000000000000ull, 0x3ff8000000000000ull, 0x4004000000000000ull, 0xc00c000000000000ull,
    0x3ff0000000000000ull, 0xbff0000000000000ull, 0x43e0000000000000ull, 0xc3e0000000000000ull,
    0x43f0000000000000ull, 0x41e0000000000000ull, 0xc1e0000000000000ull, 0x41f0000000000000ull,
    0x43dfffffffffffffull, 0xc3e0000000000001ull, 0x3cb0000000000000ull, 0x4330000000000001ull,
};
static const uint32_t specialF32[] = {
    0x00000000u, 0x80000000u, 0x7f800000u, 0xff800000u, 0x7fc00000u, 0xffc00001u, 0x7f800001u,
    0x7fa00abcu, 0x00000001u, 0x807fffffu, 0x00800000u, 0x7f7fffffu, 0x3f000000u, 0x3fc00000u,
    0x40200000u, 0xc0600000u, 0x3f800000u, 0xbf800000u, 0x4f000000u, 0xcf000000u, 0x4f800000u,
    0x5f000000u, 0xdf000000u, 0x5f800000u, 0x4effffffu, 0xcf000001u, 0x33800000u, 0x4b000001u,
};
#define COUNT(a) (sizeof(a) / sizeof((a)[0]))

static uint64_t gen64(void) {
    switch (next() % 16) {
    case 0: return special64[next() % COUNT(special64)];
    case 1: return next() & 0xff;
    case 2: return next() & 0xffff;
    case 3: return (uint64_t)((int64_t)(next() % 2001) - 1000);
    case 4: return specialF64[next() % COUNT(specialF64)];
    case 5: return specialF32[next() % COUNT(specialF32)];
    default: return next();
    }
}

/* One half of a vector register: random, special words, small bytes (TBL indices and small
 * lanes), or special floating-point values in its lanes. */
static uint64_t genHalf(unsigned mode) {
    uint64_t h = 0;
    switch (mode) {
    case 0: return special64[next() % COUNT(special64)];
    case 1:
    case 2:
        for (int b = 0; b < 8; b++) h |= (next() % 80) << (8 * b);
        return h;
    case 3: return specialF64[next() % COUNT(specialF64)];
    case 4:
        return specialF32[next() % COUNT(specialF32)] |
               (uint64_t)specialF32[next() % COUNT(specialF32)] << 32;
    case 5: return next() & 0x00ff00ff00ff00ffull;
    default: return next();
    }
}

/* The inputs of a form without SVE state: the stream the Apple check has always used. */
static void genRegs(struct regs *r) {
    memset(r, 0, sizeof *r);
    for (int k = 0; k < 8; k++) {
        unsigned mode = next() % 12;
        uint64_t lo = genHalf(mode), hi = genHalf(next() % 3 ? mode : next() % 12);
        memcpy(&r->v[k][0], &lo, 8);
        memcpy(&r->v[k][8], &hi, 8);
    }
    for (int k = 0; k < 8; k++) r->x[k] = gen64();
    r->nzcv = (next() & 0xf) << 28;
    /* the bits FPSR has in AArch64: IOC, DZC, OFC, UFC, IXC, IDC and QC */
    r->fpsr = next() & 0x0800009full;
}

/* The predicate bits of one element per lane, for elements of 1, 2, 4 and 8 bytes. */
static const uint16_t canonical[4] = {0xffff, 0x5555, 0x1111, 0x0101};

/* A predicate: all-true ones of each element size and other patterns, a random one with a bit
 * per element of a size, the first k elements of a size, or 16 random bits. */
static uint16_t genPred(void) {
    static const uint16_t pat[] = {0xffff, 0x5555, 0x1111, 0x0101, 0x0000, 0x00ff,
                                   0xff00, 0x000f, 0x0f0f, 0x3333, 0x8000, 0x0001};
    unsigned es = (unsigned)(next() % 4), eb = 1u << es, k;
    switch (next() % 8) {
    case 0:
    case 1: return pat[next() % COUNT(pat)];
    case 2:
    case 3: return (uint16_t)(next() & canonical[es]);
    case 4:
        k = (unsigned)(next() % (16 / eb + 1));
        return (uint16_t)(canonical[es] & ((1u << (k * eb)) - 1));
    default: return (uint16_t)next();
    }
}

/* A monotonic predicate (ones from bit 0, then zeros), all true half of the time. */
static uint16_t genMonotonic(void) {
    unsigned k = next() % 2 ? 16 : (unsigned)(next() % 17);
    return (uint16_t)((1u << k) - 1);
}

/* The inputs of an SVE form: the vector registers as above but with more lanes of small values
 * (TBL and DUP indices, shift amounts, a few negated) in an element size, the predicates p0-p6,
 * and monotonic p7 and FFR. */
static void genSveRegs(struct regs *r) {
    genRegs(r);
    for (int k = 0; k < 8; k++) {
        if (next() % 4 != 0) continue;
        unsigned es = (unsigned)(next() % 4), w = 8u << es, lanes = 128 / w;
        uint64_t lim = next() % 2 ? 2 * (uint64_t)lanes + 2 : (uint64_t)w + 2;
        for (unsigned e = 0; e < lanes; e++) {
            uint64_t val = next() % lim;
            if (next() % 8 == 0) val = (uint64_t)0 - val;
            for (unsigned b = 0; b < w / 8; b++) r->v[k][e * (w / 8) + b] = (uint8_t)(val >> (8 * b));
        }
    }
    for (int k = 0; k < 7; k++) r->p[k] = genPred();
    r->p[7] = genMonotonic();
    r->ffr = genMonotonic();
}

static void put32(FILE *f, uint32_t v) { fwrite(&v, 4, 1, f); }

/* The stub with its NOP must give back what it was given. */
static int roundtrip(stub_fn f, void (*gen)(struct regs *)) {
    for (int i = 0; i < 1000; i++) {
        struct regs in, o;
        gen(&in);
        memset(&o, 0, sizeof o);
        f(&in, &o);
        if (memcmp(&in, &o, sizeof in) != 0) return 0;
    }
    return 1;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "usage: native CASES SEED [OUT]\n");
        return 2;
    }
    unsigned long cases = strtoul(argv[1], NULL, 10);
    unsigned long long seed = strtoull(argv[2], NULL, 0);
    FILE *out = argc > 3 ? fopen(argv[3], "wb") : stdout;
    if (!out) {
        perror(argv[3]);
        return 1;
    }
    if ((size_t)(dm_words_end - dm_words) != NFORMS) {
        fprintf(stderr, "native: %zu words for %zu forms\n", (size_t)(dm_words_end - dm_words),
                (size_t)NFORMS);
        return 1;
    }
    /* The model pins FPCR to 0 (round to nearest even, no flush to zero, no default NaN). */
    uint64_t fpcr;
    __asm__ volatile("mrs %0, fpcr" : "=r"(fpcr));
    if (fpcr != 0) {
        fprintf(stderr, "native: FPCR is %#llx, not 0\n", (unsigned long long)fpcr);
        return 1;
    }
    unsigned vl = sve_vl();
    if (!jit_map()) {
        perror("native: mmap");
        return 1;
    }
    size_t slot = (size_t)(dm_stub_slot - dm_stub) / 4;
    size_t sve_slot = (SVE_OFF + (size_t)(dm_sve_stub_slot - dm_sve_stub)) / 4;
    install(0, dm_stub, dm_stub_end);
    if (vl == 16) install(SVE_OFF, dm_sve_stub, dm_sve_stub_end);

    rng = seed;
    if (!roundtrip(stub_at(0), genRegs) || (vl == 16 && !roundtrip(stub_at(SVE_OFF), genSveRegs))) {
        fprintf(stderr, "native: a stub does not give back its inputs\n");
        return 1;
    }

    /* What the processor has of what the forms need, for the log. */
    fprintf(stderr, "native: SVE vector length %u bits; features:", vl * 8);
    for (size_t i = 0; i < NFORMS; i++) {
        size_t j = 0;
        while (j < i && strcmp(forms[j].feature, forms[i].feature) != 0) j++;
        if (j == i) fprintf(stderr, " %s%s", forms[i].feature, have(forms[i].feature) ? "" : " (no)");
    }
    fprintf(stderr, "\n");

    fwrite("DMCHECK2", 8, 1, out);
    put32(out, (uint32_t)NFORMS);
    put32(out, (uint32_t)cases);
    put32(out, vl);
    put32(out, 0);
    for (size_t i = 0; i < NFORMS; i++) {
        uint32_t word = dm_words[i], flags = forms[i].flags;
        int sve = strncmp(forms[i].feature, "sve", 3) == 0;
        void (*gen)(struct regs *) = sve ? genSveRegs : genRegs;
        stub_fn f = stub_at(sve ? SVE_OFF : 0);
        if (sve) flags |= FLAG_SVE;
        if (!have(forms[i].feature) || (sve && vl != 16)) {
            flags |= FLAG_NOFEATURE;
        } else {
            struct regs in, o;
            patch(sve ? sve_slot : slot, word);
            rng = seed ^ (0x9e3779b97f4a7c15ull * (i + 1));
            gen(&in);
            if (!run_probe(f, &in, &o)) flags |= FLAG_REFUSED;
        }
        unsigned long n = flags & (FLAG_NOFEATURE | FLAG_REFUSED) ? 0 : cases;
        put32(out, word);
        put32(out, flags);
        put32(out, (uint32_t)strlen(forms[i].family));
        put32(out, (uint32_t)strlen(forms[i].feature));
        put32(out, (uint32_t)strlen(forms[i].text));
        fputs(forms[i].family, out);
        fputs(forms[i].feature, out);
        fputs(forms[i].text, out);
        put32(out, (uint32_t)n);
        rng = seed ^ (0x9e3779b97f4a7c15ull * (i + 1));
        for (unsigned long c = 0; c < n; c++) {
            struct regs in, o;
            gen(&in);
            memset(&o, 0, sizeof o);
            f(&in, &o);
            fwrite(&in, sizeof in, 1, out);
            fwrite(&o, sizeof o, 1, out);
        }
    }
    if (fflush(out) != 0 || (out != stdout && fclose(out) != 0)) {
        perror("native: write");
        return 1;
    }
    return 0;
}
