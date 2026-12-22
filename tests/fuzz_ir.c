/* The IR's builder fed what a frontend might: each input a program of
   manyan_ir_ calls, their handles, counts, names and kinds drawn from its
   bytes, bad ones too, then the builder checked. Nothing may crash, leak
   or hang: a misuse ends in the builder's first error, a model that
   cannot be checked in a check's ordinary error. A libFuzzer target
   (-fsanitize=fuzzer); built without it, a driver of random programs:
   fuzz_ir [RUNS [SEED]], or fuzz_ir FILE... to run inputs. `make fuzz-ir`. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>
#include "../manyan.h"
#include "../manyan-std.h"

typedef struct { const uint8_t *p; size_t n; } In;
static unsigned take(In *in) { if (!in->n) return 0; in->n--; return *in->p++; }

/* Unused handles of each sort, as a frontend's are: E expressions, N names
   and calls, P parameters, B bounds, T paths, D definitions, U other units. */
enum { E, N, P, B, T, D, U, SORTS };
static ManyanNode pool[SORTS][64];
static int npool[SORTS];
static void put(int sort, ManyanNode h) { if (h && npool[sort] < 64) pool[sort][npool[sort]++] = h; }

static ManyanIR *ir;

/* A part of sort: one unused, taken from its pool, or a new leaf; now and
   then a wrong one. */
static ManyanNode part(In *in, int sort) {
    unsigned b = take(in);
    if (b < 2) return b == 0 ? 0 : (ManyanNode)take(in) * 977u;
    if (b < 4) return pool[(sort + 1) % SORTS][0];
    if (!npool[sort]) {
        static const char *const x[] = {"x"};
        return sort == E ? manyan_ir_int(ir, b % 3) : sort == N ? manyan_ir_name(ir, "x") : sort == D ? manyan_ir_define(ir, "f", 0, NULL, manyan_ir_bool(ir, 1)) : sort == P ? manyan_ir_param(ir, "p", 0)
               : sort == B ? manyan_ir_bounds(ir, 1, x, 0, manyan_ir_op(ir, MANYAN_OP_BOOLEAN, 0, NULL))
               : sort == T ? manyan_ir_path(ir, 1, NULL, x) : manyan_ir_variable(ir, "y");
    }
    int i = (int)(b % (unsigned)npool[sort]);
    ManyanNode h = pool[sort][i];
    pool[sort][i] = pool[sort][--npool[sort]];
    return h;
}

static const char *const names[] = {"x", "y", "Init", "Next", "Inv", "Naturals", "Sequences", "FiniteSets", "TLC", "M", "+", "-", "-.",
                                    "\\cup", "..", "Len", "Append", "f", "S", "p", "q", "Integers", "\\div", "<", "N", "1", "<<", ":", "()", "lab", "\\in", NULL};
static const char *name(In *in) {
    unsigned b = take(in);
    return b == 255 ? NULL : b == 254 ? "" : names[b % (sizeof names / sizeof *names - 1)];
}

static long sound, checked;   /* builders with no error; checks run */

static void run(const uint8_t *data, size_t size) {
    In in = {data, size};
    ir = manyan_ir_new(MANYAN_IR_VERSION);
    if (!ir) return;
    memset(npool, 0, sizeof npool);
    int check = take(&in) & 1;
    ManyanNode k[8];
    const char *ns[8];
    manyan_ir_module(ir, "M");
    if (take(&in) & 1) manyan_ir_extends(ir, "Naturals");
    if (take(&in) & 1) manyan_ir_extends(ir, name(&in));
    for (int steps = 0; in.n && steps < 300; steps++) {
        unsigned op = take(&in), n = take(&in) % 4 + (take(&in) < 10 ? 0 : 1);
        for (unsigned i = 0; i < 8; i++) ns[i] = name(&in);
        if (take(&in) < 30) manyan_ir_locate(ir, (int)take(&in) - (take(&in) < 8), (int)take(&in), (int)take(&in), (int)take(&in));
        switch (op % 42) {
        case 0: put(E, manyan_ir_bool(ir, (int)take(&in) & 1)); break;
        case 1: put(E, manyan_ir_int(ir, (int64_t)take(&in) - 20)); break;
        case 2: put(E, manyan_ir_string(ir, ns[0] ? ns[0] : NULL, ns[0] ? strlen(ns[0]) : take(&in))); break;
        case 3: put(take(&in) & 1 ? E : N, manyan_ir_name(ir, ns[0])); break;
        case 4: for (unsigned i = 0; i < n; i++) k[i] = part(&in, E);
            put(take(&in) & 1 ? E : N, manyan_ir_call(ir, ns[0], n, k)); break;
        case 5: {   /* mostly with the parts it takes */
            static const unsigned char arity[] = {2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 0, 0, 3, 3, 2, 3, 2, 2, 2, 2};
            unsigned o = take(&in) % 37;
            if (o < sizeof arity && take(&in) > 20) n = arity[o];
            for (unsigned i = 0; i < n; i++) k[i] = part(&in, E);
            put(E, manyan_ir_op(ir, (ManyanOp)o, n, k)); break; }
        case 6: put(B, manyan_ir_bounds(ir, n, ns, take(&in) < 30, take(&in) < 40 ? 0 : part(&in, E))); break;
        case 7: { for (unsigned i = 0; i < n; i++) k[i] = part(&in, B);
            ManyanNode body = part(&in, E);
            unsigned b = take(&in);
            put(E, manyan_ir_bind(ir, (ManyanBinder)(b < 4 ? b + 8 : b < 20 ? b % 2 + 6 : b % 6), b % 6 == 2 || b % 6 == 3 ? 1 : n, k, body)); break; }
        case 8: { for (unsigned i = 0; i < n; i++) k[i] = part(&in, D);
            ManyanNode body = part(&in, E);
            put(E, manyan_ir_let(ir, n, k, body)); break; }
        case 9: k[0] = part(&in, E), k[1] = part(&in, E), k[2] = part(&in, E); put(E, manyan_ir_if(ir, k[0], k[1], k[2])); break;
        case 10: { ManyanNode g[4], a[4];
            for (unsigned i = 0; i < n; i++) g[i] = part(&in, E), a[i] = part(&in, E);
            put(E, manyan_ir_case(ir, n, g, a, take(&in) & 1 ? part(&in, E) : 0)); break; }
        case 11: case 12: for (unsigned i = 0; i < n; i++) k[i] = part(&in, E);
            put(E, (op % 42 == 11 ? manyan_ir_record : manyan_ir_record_set)(ir, n, ns, k)); break;
        case 13: k[0] = part(&in, E); put(E, manyan_ir_field(ir, k[0], ns[0])); break;
        case 14: { const char *f[4];
            for (unsigned i = 0; i < n; i++) f[i] = take(&in) & 1 ? ns[i] : NULL, k[i] = f[i] ? 0 : part(&in, E);
            put(T, manyan_ir_path(ir, n, k, f)); break; }
        case 15: { ManyanNode f = part(&in, E), p[4], v[4];
            for (unsigned i = 0; i < n; i++) p[i] = part(&in, T), v[i] = part(&in, E);
            put(E, manyan_ir_except(ir, f, n, p, v)); break; }
        case 16: put(E, manyan_ir_at(ir)); break;
        case 17: k[0] = part(&in, E), k[1] = part(&in, E); put(E, manyan_ir_fairness(ir, take(&in) & 1, k[0], k[1])); break;
        case 18: { for (unsigned i = 0; i < n; i++) k[i] = part(&in, P);
            ManyanNode body = part(&in, E);
            put(E, manyan_ir_lambda(ir, n, k, body)); break; }
        case 19: put(P, manyan_ir_param(ir, ns[0], (int)take(&in) % 3)); break;
        case 20: put(U, manyan_ir_constant(ir, ns[0], (int)take(&in) % 3)); break;
        case 21: put(U, manyan_ir_variable(ir, ns[0])); break;
        case 22: { for (unsigned i = 0; i < n; i++) k[i] = part(&in, P);
            ManyanNode body = part(&in, E);
            put(D, manyan_ir_define(ir, ns[0], n, k, body)); break; }
        case 23: { for (unsigned i = 0; i < n; i++) k[i] = part(&in, B);
            ManyanNode body = part(&in, E);
            put(D, manyan_ir_function_def(ir, ns[0], n, k, body)); break; }
        case 24: put(D, manyan_ir_recursive(ir, ns[0], (int)take(&in) % 3)); break;
        case 25: { ManyanNode p[2], x[4];
            unsigned np = take(&in) % 2;
            for (unsigned i = 0; i < np; i++) p[i] = part(&in, P);
            for (unsigned i = 0; i < n; i++) x[i] = part(&in, E);
            put(D, manyan_ir_instance(ir, take(&in) & 1 ? ns[0] : NULL, np, p, take(&in) & 1 ? "M" : ns[1], n, ns + 2, x)); break; }
        case 26: k[0] = part(&in, E); put(U, manyan_ir_assume(ir, take(&in) & 1 ? ns[0] : NULL, k[0])); break;
        case 27: k[0] = part(&in, E); put(U, manyan_ir_theorem(ir, take(&in) & 1 ? ns[0] : NULL, k[0])); break;
        case 28: manyan_ir_add(ir, part(&in, D), take(&in) < 30); break;
        case 29: manyan_ir_add(ir, part(&in, U), take(&in) < 3); break;
        case 30: { unsigned m = take(&in) % 16;
            manyan_ir_model(ir, (ManyanModel)m, m == MANYAN_MODEL_CHECK_DEADLOCK && take(&in) > 8 ? "FALSE" : ns[0]); break; }
        case 31: manyan_ir_assign(ir, ns[0], part(&in, E)); break;
        case 32: { ManyanNode pre = part(&in, N);
            for (unsigned i = 0; i < n; i++) k[i] = part(&in, E);
            put(E, manyan_ir_through(ir, pre, ns[0], n, k)); break; }
        case 33: if (npool[N] && take(&in) < 40) manyan_ir_locate_part(ir, pool[N][take(&in) % npool[N]], 0, 1, 1, 1, 2); break;
        case 34: k[0] = part(&in, E); put(E, manyan_ir_label(ir, ns[0], n, ns + 1, k[0])); break;
        case 35: { for (unsigned i = 0; i < n; i++) k[i] = part(&in, E);
            ManyanNode goal = part(&in, E);
            put(E, manyan_ir_assume_prove(ir, n, k, goal)); break; }
        case 36: k[0] = part(&in, E); put(U, manyan_ir_axiom(ir, take(&in) & 1 ? ns[0] : NULL, k[0])); break;
        case 37: manyan_ir_nested(ir, ns[0]); break;
        case 38: manyan_ir_end(ir); break;
        case 39: { for (unsigned i = 0; i < n; i++) k[i] = part(&in, E);
            ManyanNode v = part(&in, E);
            manyan_ir_assign_in(ir, take(&in) & 1 ? ns[1] : NULL, ns[0], n, k, v); break; }
        case 40: manyan_ir_replace_in(ir, take(&in) & 1 ? ns[1] : NULL, ns[0], ns[2]); break;
        case 41: { static const char *const nums[] = {"7", "\\h1F", "\\b101", "\\o17", "1.5", "\\h", "1.", "\\x1", "0042", "99999999999999999999999"};
            put(E, manyan_ir_numeral(ir, nums[take(&in) % 10])); break; }
        }
    }
    sound += !manyan_ir_error(ir);
    if (check) {   /* checked, with a bound on its time and memory */
        checked += !manyan_ir_error(ir);
        fflush(stdout);
        int saved = dup(1);
        if (!freopen("/dev/null", "w", stdout)) abort();
        manyan_check_ir(ir, &(ManyanOptions){.check_deadlock = 1, .timeout = 2, .memory = 512 << 20});
        fflush(stdout);
        dup2(saved, 1), close(saved);
    }
    manyan_ir_free(ir);
}

int LLVMFuzzerTestOneInput(const uint8_t *data, size_t size) {
    static int ready;
    if (!ready) ready = !manyan_std_init();
    run(data, size);
    return 0;
}

#ifndef FUZZING
int main(int argc, char **argv) {
    if (argc > 1 && access(argv[1], R_OK) == 0) {   /* inputs from files */
        for (int i = 1; i < argc; i++) {
            FILE *f = fopen(argv[i], "rb");
            static uint8_t buf[1 << 16];
            size_t n = f ? fread(buf, 1, sizeof buf, f) : 0;
            if (f) fclose(f);
            LLVMFuzzerTestOneInput(buf, n);
        }
        return 0;
    }
    long runs = argc > 1 ? atol(argv[1]) : 1000;
    srand(argc > 2 ? (unsigned)atol(argv[2]) : 1);
    for (long r = 0; r < runs; r++) {
        static uint8_t buf[4096];
        size_t n = (size_t)rand() % (rand() % 2 ? 400 : sizeof buf);
        for (size_t i = 0; i < n; i++) buf[i] = (uint8_t)rand();
        LLVMFuzzerTestOneInput(buf, n);
    }
    fprintf(stderr, "fuzz_ir: %ld programs, %ld built without error, %ld of them checked\n", runs, sound, checked);
    return 0;
}
#endif
