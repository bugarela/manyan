/* manyan-jit: with -jit, the compiled checks and guards (Fast) as C, built
   by the system's C compiler into a library that is loaded at once. Each
   function generated is a node's: it runs the node and the nodes below it
   that it knows, as their FRUNs do, and calls any other by its run; it
   becomes the node's run. A node the library cannot be built or loaded
   for is run as before.

   Part of manyan.c, which includes it after the nodes it knows. */

static int jit_on;            /* -jit */
static long jit_after = 4096; /* the expansions before the first build: MANYAN_JIT_AFTER, 0 in the tests */
static int jit_builds;        /* of this check: the next is after jit_after * 4^jit_builds expansions */
static Fast **jit_nodes;      /* every node made with -jit, until compiled */
static int njit_nodes, capjit_nodes;

static void jit_note(Fast *f) {
    if (njit_nodes == capjit_nodes) {
        capjit_nodes = capjit_nodes ? 2 * capjit_nodes : 1024;
        jit_nodes = xrealloc(jit_nodes, sizeof *jit_nodes * (size_t)capjit_nodes);
    }
    jit_nodes[njit_nodes++] = f;
}

static void jit_compile(void);

/* Builds the nodes noted so far once idx states were expanded, the
   first time after jit_after of them, then after four times as many. */
static void jit_expanding(long idx) {
    long at = jit_after;
    for (int i = 0; i < jit_builds; i++) at = at ? at * 4 : 1;
    if (idx != at || jit_builds > 12) return;
    jit_builds++;
    jit_compile();
}

#if FORKS
#include <dlfcn.h>

/* What generated code reads and calls in here. */
typedef struct {
    Value *t, *f, ***cur, ***next, **consts;
    Fast **nodes;
    int (*eq)(Value *, Value *);
    int (*in)(Value *, Value *);
    Value *(*mk_int)(int64_t);
    int *wide;
    Value *(*apply)(Fast *, Value *, Value *);
    int (*index)(Value *, Value *);
    Value **small;
} JitApi;

static int jit_eq(Value *a, Value *b) { return fast_eq(a, b); }
static Value *jit_apply(Fast *f, Value *g, Value *x) { return apply_node(f, g, x); }

/* The nodes the generated code knows, and how many it inlines. */
static int jit_intk(FastFn r) { return r == fr_lt_k || r == fr_le_k || r == fr_gt_k || r == fr_ge_k || r == fr_add_k || r == fr_sub_k; }
static int jit_apply_kind(FastFn r) { return r == fr_apply || r == fr_apply_var || r == fr_apply_var_slot; }

static int jit_known(Fast *f) {
    FastFn r = f->run;
    for (int i = 0; i < f->n; i++) if (!f->a[i]) return 0;   /* of a compilation given up */
    if (jit_intk(r) || jit_apply_kind(r) || r == fr_dot || r == fr_dot_slot || r == fr_kept_var) return 1;
    if (r == fr_intop) return f->i == '<' || f->i == 'l' || f->i == '>' || f->i == 'g' || f->i == '+' || f->i == '-' || f->i == '*';
    return r == fr_const || r == fr_var || r == fr_slot || r == fr_and || r == fr_or || r == fr_not || r == fr_implies ||
           r == fr_equiv || r == fr_eq || r == fr_eq_atom || r == fr_if || r == fr_in_const;
}

/* The nodes of a build, each numbered by its address: those noted since
   the last, and any of an earlier build their code calls. */
typedef struct { Fast *f; int i; } JitIndex;
static JitIndex *jit_index;
static size_t jit_index_cap;
static Fast **jit_built;
static int njit_built, capjit_built;

static void jit_place(Fast *f, int i) {
    size_t j = (size_t)fmix((uint64_t)(uintptr_t)f) & (jit_index_cap - 1);
    while (jit_index[j].f) j = (j + 1) & (jit_index_cap - 1);
    jit_index[j] = (JitIndex){f, i};
}

static int jit_number(Fast *f) {
    size_t j = (size_t)fmix((uint64_t)(uintptr_t)f) & (jit_index_cap - 1);
    for (; jit_index[j].f; j = (j + 1) & (jit_index_cap - 1))
        if (jit_index[j].f == f) return jit_index[j].i;
    if (njit_built == capjit_built) {
        capjit_built *= 2;
        jit_built = xrealloc(jit_built, sizeof *jit_built * (size_t)capjit_built);
    }
    if (2 * (size_t)(njit_built + 1) > jit_index_cap) {   /* half full at most */
        xfree(jit_index);
        jit_index_cap *= 2;
        jit_index = xcalloc(jit_index_cap, sizeof *jit_index);
        for (int i = 0; i < njit_built; i++) jit_place(jit_built[i], i);
    }
    jit_built[njit_built] = f;
    jit_place(f, njit_built);
    return njit_built++;
}

typedef struct { Buf *b; int tmp, label; } JitOut;

/* Code computing f into a new temporary, whose number it returns: NULL
   where the node's FRUN returns NULL. */
static int jit_expr(JitOut *o, Fast *f) {
    Buf *b = o->b;
    int t = o->tmp++, k = jit_number(f);
    FastFn r = f->run;
    if (!jit_known(f)) {
        buf_printf(b, "V *t%d = RUN(%d);\n", t, k);
        return t;
    }
    if (r == fr_const) buf_printf(b, "V *t%d = A->consts[%d];\n", t, k);
    else if (r == fr_var) buf_printf(b, "V *t%d = (*A->cur)[%d];\n", t, f->i);
    else if (r == fr_slot) buf_printf(b, "V *t%d = s[%d];\n", t, f->i);
    else if (r == fr_and || r == fr_or) {
        int l = o->label++, stop = r == fr_or;   /* \/ stops at TRUE, /\ at FALSE */
        buf_printf(b, "V *t%d = %s;\n", t, stop ? "A->f" : "A->t");
        for (int i = 0; i < f->n; i++) {
            int x = jit_expr(o, f->a[i]);
            buf_printf(b, "if (!t%d || K(t%d) != 0) { t%d = 0; goto L%d; }\n", x, x, t, l);
            buf_printf(b, "if (%sI(t%d)) { t%d = t%d; goto L%d; }\n", stop ? "" : "!", x, t, x, l);
        }
        buf_printf(b, "L%d:;\n", l);
    } else if (r == fr_not) {
        int x = jit_expr(o, f->a[0]);
        buf_printf(b, "V *t%d = t%d && K(t%d) == 0 ? BOOL(!I(t%d)) : 0;\n", t, x, x, x);
    } else if (r == fr_implies) {
        int l = o->label++, x = jit_expr(o, f->a[0]);
        buf_printf(b, "V *t%d = 0;\nif (!t%d || K(t%d) != 0) goto L%d;\nif (!I(t%d)) { t%d = A->t; goto L%d; }\n", t, x, x, l, x, t, l);
        int y = jit_expr(o, f->a[1]);
        buf_printf(b, "t%d = t%d && K(t%d) == 0 ? t%d : 0;\nL%d:;\n", t, y, y, y, l);
    } else if (r == fr_equiv || r == fr_eq || r == fr_intop) {
        int l = o->label++, x = jit_expr(o, f->a[0]);
        buf_printf(b, "V *t%d = 0;\nif (!t%d) goto L%d;\n", t, x, l);
        int y = jit_expr(o, f->a[1]);
        buf_printf(b, "if (!t%d) goto L%d;\n", y, l);
        if (r == fr_equiv) buf_printf(b, "if (K(t%d) == 0 && K(t%d) == 0) t%d = BOOL(I(t%d) == I(t%d));\n", x, y, t, x, y);
        else if (r == fr_eq) buf_printf(b, "t%d = BOOL(EQ(t%d, t%d) == %d);\n", t, x, y, !f->i);
        else {
            buf_printf(b, "if (K(t%d) == 1 && K(t%d) == 1) {\n", x, y);
            const char *cmp = f->i == '<' ? "<" : f->i == 'l' ? "<=" : f->i == '>' ? ">" : f->i == 'g' ? ">=" : NULL;
            if (cmp) buf_printf(b, "t%d = BOOL(I(t%d) %s I(t%d));\n", t, x, cmp, y);
            else {
                const char *op = f->i == '+' ? "add" : f->i == '-' ? "sub" : "mul";
                buf_printf(b, "int64_t v; if (!__builtin_%s_overflow(I(t%d), I(t%d), &v) && (*A->wide || v == (int32_t)v)) t%d = A->mk_int(v);\n",
                           op, x, y, t);
            }
            buf_puts(b, "}\n");
        }
        buf_printf(b, "L%d:;\n", l);
    } else if (r == fr_eq_atom) {   /* the right operand an atom, known now */
        Value *c = f->a[1]->v;
        int x = jit_expr(o, f->a[0]);
        buf_printf(b, "V *t%d = !t%d ? 0 : BOOL((K(t%d) == %d ? I(t%d) == INT64_C(%" PRId64 ") : EQ(t%d, A->consts[%d])) == %d);\n",
                   t, x, x, c->kind, x, c->u.i, x, jit_number(f->a[1]), !f->i);
    } else if (r == fr_if) {
        int l = o->label++, x = jit_expr(o, f->a[0]);
        buf_printf(b, "V *t%d = 0;\nif (!t%d || K(t%d) != 0) goto L%d;\nif (I(t%d)) {\n", t, x, x, l, x);
        int y = jit_expr(o, f->a[1]);
        buf_printf(b, "t%d = t%d;\n} else {\n", t, y);
        int z = jit_expr(o, f->a[2]);
        buf_printf(b, "t%d = t%d;\n}\nL%d:;\n", t, z, l);
    } else if (r == fr_in_const) {   /* the set known now: of atoms of one kind, each compared */
        Value *set = f->a[1]->v;
        int x = jit_expr(o, f->a[0]), atoms = set->kind == V_SET && !set->u.set.product && set->n <= 16;
        for (int i = 0; i < set->n && atoms; i++) atoms = fast_atom(set->u.set.elems[i]) && set->u.set.elems[i]->kind == set->u.set.elems[0]->kind;
        buf_printf(b, "V *t%d = 0;\nif (t%d) {\n", t, x);
        if (atoms && set->n) {
            buf_printf(b, "if (K(t%d) == %d) t%d = BOOL((0", x, set->u.set.elems[0]->kind, t);
            for (int i = 0; i < set->n; i++) buf_printf(b, " || I(t%d) == INT64_C(%" PRId64 ")", x, set->u.set.elems[i]->u.i);
            buf_printf(b, ") == %d);\nelse ", !f->i);
        }
        buf_printf(b, "t%d = BOOL(A->in(t%d, A->consts[%d]) == %d);\n}\n", t, x, jit_number(f->a[1]), !f->i);
    } else if (jit_intk(r)) {   /* x op k, k known now */
        int64_t c = f->a[1]->v->u.i;
        int x = jit_expr(o, f->a[0]);
        buf_printf(b, "V *t%d = 0;\nif (t%d && K(t%d) == 1) {\n", t, x, x);
        if (r == fr_add_k || r == fr_sub_k)
            buf_printf(b, "int64_t v; if (!__builtin_%s_overflow(I(t%d), INT64_C(%" PRId64 "), &v) && (*A->wide || v == (int32_t)v)) t%d = INT(v);\n",
                       r == fr_add_k ? "add" : "sub", x, c, t);
        else buf_printf(b, "t%d = BOOL(I(t%d) %s INT64_C(%" PRId64 "));\n", t, x, r == fr_lt_k ? "<" : r == fr_le_k ? "<=" : r == fr_gt_k ? ">" : ">=", c);
        buf_puts(b, "}\n");
    } else if (r == fr_kept_var) {   /* UNCHANGED x */
        buf_printf(b, "V *t%d = *A->next && (*A->next)[%d] ? BOOL(EQ((*A->cur)[%d], (*A->next)[%d])) : 0;\n", t, f->i, f->i, f->i);
    } else if (jit_apply_kind(r)) {   /* g[x]: AP, apply_node's ways */
        int g, x;
        if (r == fr_apply) g = jit_expr(o, f->a[0]);
        else g = o->tmp++, buf_printf(b, "V *t%d = (*A->cur)[%d];\n", g, f->a[0]->i);
        int l = o->label++;
        buf_printf(b, "V *t%d = 0;\nif (!t%d) goto L%d;\n", t, g, l);
        if (r == fr_apply_var_slot) x = o->tmp++, buf_printf(b, "V *t%d = s[%d];\n", x, f->a[1]->i);
        else x = jit_expr(o, f->a[1]);
        buf_printf(b, "if (t%d) t%d = AP(A->nodes[%d], t%d, t%d);\nL%d:;\n", x, t, k, g, x, l);
    } else if (r == fr_dot || r == fr_dot_slot) {   /* r.a: the field's place kept for the next record */
        int x;
        if (r == fr_dot) x = jit_expr(o, f->a[0]);
        else x = o->tmp++, buf_printf(b, "V *t%d = s[%d];\n", x, f->a[0]->i);
        buf_printf(b, "V *t%d = 0;\nif (t%d && K(t%d) == %d && MADE(t%d) == %d) {\n", t, x, x, V_FCN, x, MADE_RECORD);
        buf_printf(b, "static int at = -1; int i = at;\n");
        buf_printf(b, "if (i < 0 || i >= N(t%d) || KEYS(t%d)[i] != A->consts[%d]) at = i = A->index(t%d, A->consts[%d]);\n", x, x, k, x, k);
        buf_printf(b, "if (i >= 0) t%d = VALS(t%d)[i];\n}\n", t, x);
    }
    return t;
}

/* Builds and loads the nodes noted since the last time: each known node
   that is not below another (a region's root) becomes a function. */
static void jit_compile(void) {
    int n = njit_nodes;
    if (!n) return;
    jit_built = jit_nodes, njit_built = 0, capjit_built = capjit_nodes;
    jit_nodes = NULL, njit_nodes = capjit_nodes = 0;
    for (jit_index_cap = 64; jit_index_cap < 4 * (size_t)n; jit_index_cap *= 2) {}
    jit_index = xcalloc(jit_index_cap, sizeof *jit_index);
    for (int i = 0; i < n; i++) jit_number(jit_built[i]);
    /* below: a node a known node computes in its own code; a root, a known node not below one */
    char *below = xcalloc((size_t)n, 1);
    for (int i = 0; i < n; i++) {
        Fast *f = jit_built[i];
        if (!jit_known(f) || f->run == fr_apply_var_slot || f->run == fr_dot_slot || f->run == fr_kept_var) continue;
        int from = f->run == fr_apply_var, to = f->run == fr_eq_atom || f->run == fr_in_const || jit_intk(f->run) || f->run == fr_dot ? 1 : f->n;
        for (int c = from; c < to; c++) {
            int k = jit_number(f->a[c]);
            if (k < n) below[k] = 1;
        }
    }
    Buf b = {0};
    buf_puts(&b, "#include <stdint.h>\ntypedef struct V V;\ntypedef V *(*Fn)(void *, V **);\n");
    buf_printf(&b, "typedef struct { V *t, *f, ***cur, ***next, **consts; void **nodes; int (*eq)(V *, V *); int (*in)(V *, V *); V *(*mk_int)(int64_t); int *wide;\n"
               "  V *(*apply)(void *, V *, V *); int (*index)(V *, V *); V **small; } Api;\n");
    buf_printf(&b, "static Api *A;\nvoid jit_init(Api *a) { A = a; }\n");
    buf_printf(&b, "#define K(v) (*(const unsigned char *)(v))\n#define I(v) (*(const int64_t *)((const char *)(v) + %zu))\n", offsetof(Value, u.i));
    buf_printf(&b, "#define MADE(v) (((const unsigned char *)(v))[%zu])\n#define N(v) (*(const int *)((const char *)(v) + %zu))\n",
               offsetof(Value, made), offsetof(Value, n));
    buf_printf(&b, "#define KEYS(v) (*(V *const **)((const char *)(v) + %zu))\n#define VALS(v) (*(V *const **)((const char *)(v) + %zu))\n",
               offsetof(Value, u.fcn.keys), offsetof(Value, u.fcn.vals));
    buf_puts(&b, "#define BOOL(c) ((c) ? A->t : A->f)\n#define RUN(k) ((*(Fn *)A->nodes[k])(A->nodes[k], s))\n");
    buf_puts(&b, "#define INT(v) ((v) >= -1 && (v) < 1023 && A->small[(v) + 1] ? A->small[(v) + 1] : A->mk_int(v))\n");
    buf_puts(&b, "#define EQ(x, y) ((x) == (y) || (K(x) == K(y) && K(x) <= 3 ? I(x) == I(y) : A->eq(x, y)))\n");
    /* apply_node: a tuple's, consecutive numbers' or model values', a key of x's kind of at most 64, else its own */
    buf_printf(&b, "static inline V *AP(void *f, V *g, V *x) {\n"
                   "if (K(g) == %d && K(x) == %d && I(x) >= 1 && I(x) <= N(g)) return VALS(g)[I(x) - 1];\n"
                   "if (K(g) != %d || K(x) > %d) return A->apply(f, g, x);\n"
                   "int n = N(g);\nV *const *k = KEYS(g);\n"
                   "if (n && (K(x) == %d || K(x) == %d) && K(k[0]) == K(x) && (K(x) == %d || K(k[n - 1]) == %d)) {\n"
                   "int64_t i = I(x) - I(k[0]);\nif (i >= 0 && i < n && K(k[i]) == K(x) && I(k[i]) == I(x)) return VALS(g)[i];\n}\n"
                   "if (n <= 64) for (int i = 0; i < n; i++) if (K(k[i]) == K(x) && I(k[i]) == I(x)) return VALS(g)[i];\n"
                   "return A->apply(f, g, x);\n}\n",
               V_TUPLE, V_INT, V_FCN, V_MODEL, V_INT, V_MODEL, V_INT, V_MODEL);
    int *roots = xcalloc((size_t)n, sizeof *roots), nroots = 0;
    for (int i = 0; i < n; i++) {
        Fast *f = jit_built[i];
        if (below[i] || !jit_known(f) || f->run == fr_const || f->run == fr_var || f->run == fr_slot) continue;
        JitOut o = {&b, 0, 0};
        buf_printf(&b, "V *j%d(void *f, V **s) {\n(void)f;\n", i);
        int t = jit_expr(&o, f);
        buf_printf(&b, "return t%d;\n}\n", t);
        roots[nroots++] = i;
    }
    xfree(below);
    Fast **nodes = jit_built;
    int all = njit_built;
    xfree(jit_index);
    jit_index = NULL, jit_built = NULL;
    if (!nroots) { xfree(roots), xfree(nodes), xfree(b.s); return; }
    /* built in a directory of its own, removed once loaded */
    const char *tmp = getenv("TMPDIR");
    char dir[4096], src[4200], lib[4200];
    snprintf(dir, sizeof dir, "%s/manyan-jit-XXXXXX", tmp && *tmp ? tmp : "/tmp");
    void *h = NULL;
    if (mkdtemp(dir)) {
        snprintf(src, sizeof src, "%s/jit.c", dir);
        snprintf(lib, sizeof lib, "%s/jit.so", dir);
        FILE *fp = fopen(src, "w");
        if (fp && fwrite(b.s, 1, b.n, fp) == b.n && !fclose(fp)) {
            const char *cc = getenv("MANYAN_JIT_CC");
            pid_t pid = fork();
            if (pid == 0) {
                execlp(cc && *cc ? cc : "cc", cc && *cc ? cc : "cc", "-O2", "-fPIC", "-shared", "-w", "-o", lib, src, (char *)NULL);
                _exit(127);
            }
            int status;
            if (pid > 0 && waitpid(pid, &status, 0) == pid && WIFEXITED(status) && !WEXITSTATUS(status)) h = dlopen(lib, RTLD_NOW | RTLD_LOCAL);
        } else if (fp) fclose(fp);
        if (!getenv("MANYAN_JIT_KEEP")) { remove(src), remove(lib), rmdir(dir); }
    }
    xfree(b.s);
    void (*init)(JitApi *) = h ? (void (*)(JitApi *))dlsym(h, "jit_init") : NULL;
    if (!init) {
        fprintf(stderr, "manyan: -jit: the generated code was not built or loaded; checking without it\n");
        xfree(roots), xfree(nodes);
        return;
    }
    JitApi *api = xcalloc(1, sizeof *api);
    Value **consts = xcalloc((size_t)all, sizeof *consts);
    for (int i = 0; i < all; i++) consts[i] = nodes[i]->v;
    *api = (JitApi){TRUEV, FALSEV, &cur_state, &next_state, consts, nodes, jit_eq, fast_in, mk_int, &wide_ints, jit_apply, fcn_index, small_ints};
    init(api);
    for (int r = 0; r < nroots; r++) {
        char name[32];
        snprintf(name, sizeof name, "j%d", roots[r]);
        FastFn fn = (FastFn)dlsym(h, name);
        if (fn) nodes[roots[r]]->run = fn;
    }
    xfree(roots);
}
#else
static void jit_compile(void) {
    if (njit_nodes) fprintf(stderr, "manyan: -jit is not available here; checking without it\n");
    njit_nodes = 0;
}
#endif
