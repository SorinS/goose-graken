/* Graken's own file (Apache License 2.0; see NOTICE).
 *
 * native.c: the processor's half of the Apple silicon check of DeepMind's AArch64 model.
 *
 * Runs every instruction of forms.h on this processor, CASES times each, on random inputs: the
 * vector registers v0-v7, the general-purpose registers x0-x7, NZCV and FPSR. Each instruction is
 * the 32-bit word clang's integrated assembler made of its text, patched into a copy of a small
 * stub in a MAP_JIT page; the stub loads the inputs, executes the word and stores the same
 * registers back. The records go to OUT (or standard output) for SiliconEval.lean, which runs the
 * same words on the same inputs in the model and compares:
 *
 *   header   "DMAPPLE1", u32 forms, u32 cases
 *   a form   u32 word, u32 family length, u32 text length, family, text, then for each case
 *            the inputs and the outputs, 208 bytes each: v0-v7 (16 bytes each, little-endian,
 *            byte 0 is bits 7..0), x0-x7 (8 bytes each), NZCV (8 bytes, as MRS reads it), FPSR
 *            (8 bytes)
 *
 * All little-endian. Build: clang -O2 -mcpu=apple-m1 -o native native.c (macOS on Apple silicon:
 * MAP_JIT, pthread_jit_write_protect_np and sys_icache_invalidate are Apple's).
 *
 *   native CASES SEED [OUT]
 */
#include <libkern/OSCacheControl.h>
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>

struct regs {
    uint8_t v[8][16];
    uint64_t x[8];
    uint64_t nzcv;
    uint64_t fpsr;
};
_Static_assert(sizeof(struct regs) == 208, "the record layout");

/* The words of forms.h, in its order, assembled by clang. */
#define F(fam, text) text "\n"
__asm__(".section __TEXT,__const\n"
        ".p2align 2\n"
        ".globl _dm_words\n"
        "_dm_words:\n"
#include "forms.h"
        ".globl _dm_words_end\n"
        "_dm_words_end:\n"
        ".text\n");
#undef F
extern const uint32_t dm_words[], dm_words_end[];

#define F(fam, text) {#fam, text},
static const struct {
    const char *family, *text;
} forms[] = {
#include "forms.h"
};
#undef F
#define NFORMS (sizeof forms / sizeof forms[0])

/* The stub: x0 points at the inputs, x1 at the outputs. It uses x8, x16 and x17 besides the
 * registers it loads, touches neither x18 nor v8-v15, and has no PC-relative instruction, so a
 * copy of it runs anywhere. The NOP at dm_stub_slot is replaced by the word under test. */
__asm__(".text\n"
        ".p2align 2\n"
        ".globl _dm_stub\n"
        "_dm_stub:\n"
        "  mov x16, x0\n"
        "  mov x17, x1\n"
        "  ldp q0, q1, [x16, #0]\n"
        "  ldp q2, q3, [x16, #32]\n"
        "  ldp q4, q5, [x16, #64]\n"
        "  ldp q6, q7, [x16, #96]\n"
        "  ldr x8, [x16, #192]\n"
        "  msr nzcv, x8\n"
        "  ldr x8, [x16, #200]\n"
        "  msr fpsr, x8\n"
        "  ldp x0, x1, [x16, #128]\n"
        "  ldp x2, x3, [x16, #144]\n"
        "  ldp x4, x5, [x16, #160]\n"
        "  ldp x6, x7, [x16, #176]\n"
        ".globl _dm_stub_slot\n"
        "_dm_stub_slot:\n"
        "  nop\n"
        "  stp q0, q1, [x17, #0]\n"
        "  stp q2, q3, [x17, #32]\n"
        "  stp q4, q5, [x17, #64]\n"
        "  stp q6, q7, [x17, #96]\n"
        "  stp x0, x1, [x17, #128]\n"
        "  stp x2, x3, [x17, #144]\n"
        "  stp x4, x5, [x17, #160]\n"
        "  stp x6, x7, [x17, #176]\n"
        "  mrs x8, nzcv\n"
        "  str x8, [x17, #192]\n"
        "  mrs x8, fpsr\n"
        "  str x8, [x17, #200]\n"
        "  ret\n"
        ".globl _dm_stub_end\n"
        "_dm_stub_end:\n");
extern const char dm_stub[], dm_stub_slot[], dm_stub_end[];

static uint32_t *jit;
static size_t slot;

static void patch(uint32_t word) {
    pthread_jit_write_protect_np(0);
    jit[slot] = word;
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(&jit[slot], 4);
}

static void run(const struct regs *in, struct regs *out) {
    ((void (*)(const struct regs *, struct regs *))(void *)jit)(in, out);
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

static void genRegs(struct regs *r) {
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

static void put32(FILE *f, uint32_t v) { fwrite(&v, 4, 1, f); }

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
    size_t len = (size_t)(dm_stub_end - dm_stub);
    slot = (size_t)(dm_stub_slot - dm_stub) / 4;
    jit = mmap(NULL, 16384, PROT_READ | PROT_WRITE | PROT_EXEC, MAP_PRIVATE | MAP_ANON | MAP_JIT,
               -1, 0);
    if (jit == MAP_FAILED) {
        perror("mmap");
        return 1;
    }
    pthread_jit_write_protect_np(0);
    memcpy(jit, dm_stub, len);
    pthread_jit_write_protect_np(1);
    sys_icache_invalidate(jit, len);

    /* The stub with its NOP must give back what it was given. */
    rng = seed;
    for (int i = 0; i < 1000; i++) {
        struct regs in, o;
        genRegs(&in);
        run(&in, &o);
        if (memcmp(&in, &o, sizeof in) != 0) {
            fprintf(stderr, "native: the stub does not give back its inputs\n");
            return 1;
        }
    }

    fwrite("DMAPPLE1", 8, 1, out);
    put32(out, (uint32_t)NFORMS);
    put32(out, (uint32_t)cases);
    for (size_t i = 0; i < NFORMS; i++) {
        uint32_t word = dm_words[i];
        put32(out, word);
        put32(out, (uint32_t)strlen(forms[i].family));
        put32(out, (uint32_t)strlen(forms[i].text));
        fputs(forms[i].family, out);
        fputs(forms[i].text, out);
        patch(word);
        rng = seed ^ (0x9e3779b97f4a7c15ull * (i + 1));
        for (unsigned long c = 0; c < cases; c++) {
            struct regs in, o;
            genRegs(&in);
            run(&in, &o);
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
