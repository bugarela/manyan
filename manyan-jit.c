/* manyan-jit: with -jit, the compiled checks and guards (Fast) and the
   generator's conjunctions (gn_and) as C, built by the system's C compiler
   into a library that is loaded at once. Each function generated is a
   node's: it runs the node and the nodes below it that it knows, as their
   FRUNs and gn_*s do, and calls any other by its run or gen; it becomes
   the node's. A node the library cannot be built or loaded for is run as
   before.

   Part of manyan.c, which includes it after the generator. */

static int jit_on;            /* -jit */
static long jit_after = -1;   /* MANYAN_JIT_AFTER, 0 in the tests: the expansions before the first build, which is then made whatever it costs */
static int jit_builds;        /* of this check */
static clock_t jit_last;      /* the CPU time at the last build */
static long jit_looked;       /* the states expanded when it last looked at the clock */
static int jit_loads;         /* the builds loaded: workers forked before one run the code before it */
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
static int jit_load(int wait);
static int jit_building(void);

/* Builds the nodes noted so far once idx states were expanded: with
   MANYAN_JIT_AFTER, after that many, then after four times as many, loaded
   at once; else once the check has run, since the last build, twice as
   long as cc would take for them, about 0.1 s and 2 ms a node (its time
   by as many processes as expand states, the search's about theirs), looking
   every 1024 states, and loaded at a look once cc is done, the check going
   on meanwhile. A short check builds nothing. Only the search builds:
   with workers, as it hands them a level, which they then take forked
   again. */
static void jit_expanding(long idx) {
    if (in_worker || (jit_builds > 12 && !jit_building())) return;
    if (jit_after >= 0) {
        long at = jit_after;
        for (int i = 0; i < jit_builds; i++) at = at ? at * 4 : 1;
        if (idx < at) return;
    } else {
        if (idx - jit_looked < 1024) return;
        jit_looked = idx;
        if (jit_building()) {
            if (jit_load(0)) jit_last = clock();
            return;
        }
        if (!njit_nodes || (clock() - jit_last) * nworkers < 2 * (CLOCKS_PER_SEC / 10 + njit_nodes * (CLOCKS_PER_SEC / 500))) return;
    }
    jit_builds++;
    jit_compile();
    if (jit_after >= 0) jit_load(1);
    jit_last = clock();
}

#if FORKS
#include <dlfcn.h>

/* What generated code reads and calls in here. */
typedef struct {
    Value *t, *f, ***cur, ***next;
    int (*eq)(Value *, Value *);
    int (*in)(Value *, Value *);
    Value *(*mk_int)(int64_t);
    int *wide;
    Value *(*apply)(Fast *, Value *, Value *);
    int (*index)(Value *, Value *);
    Value **small;
    int *assigned, *nvars;
    Value ***succ;
    int (*cont)(Value **, GCont *);
    int (*holds)(GNode *, Value **);
    int (*formulas)(GNode *, int, Value **, GCont *);
    void (*bail)(void);
    Value *(*quant)(Value *, int);
    Value **at, **at_value;
    Value *(*update)(Value *, int, Value *, Value *);
    int (*member)(Value *, Value *);
    Value *(*domain)(Value *);
    Value *(*mk_tuple)(int);
    Value *(*record)(Fast *);
    Value *(*elements)(Value *);
    unsigned *stamp;
    int *shifted;
    int64_t *level;
    void (*list_add)(List *, Value *);
    void (*bounded)(int64_t);
    Value *(*list_set)(List *);
} JitApi;

static int jit_eq(Value *a, Value *b) { return fast_eq(a, b); }
static Value *jit_apply(Fast *f, Value *g, Value *x) { return apply_node(f, g, x); }
static void jit_bounded(int64_t n) { bounded(n); }
static int jit_holds(GNode *g, Value **s) { return fg_bool(gform(g), s); }

/* A quantifier's set as fast_quant takes it: NULL where it gives up, an
   interval kept where it is the only one, else enumerated. */
static Value *jit_quant(Value *t, int one) {
    if (!is_set(t) || user_set(t)) return NULL;
    if (one && t->kind == V_INTERVAL) return interval_size(t), t;
    return enumerate(t);
}

/* fr_record's record, its values to be set. */
static Value *jit_record(Fast *f) {
    Value *r = NEW(Value);
    r->kind = V_FCN, r->n = f->n, r->made = MADE_RECORD;
    r->u.fcn.keys = f->v->u.fcn.keys;
    r->u.fcn.vals = alloc_raw(sizeof(Value *) * (size_t)f->n);
    r->u.fcn.source = source(f->e);
    return r;
}

/* gn_member's set, its elements. */
static Value *jit_elements(Value *t) {
    if (!is_set(t) || user_set(t) || (t->kind == V_LAZY && t->lazy == L_FILTER && !t->u.l.b)) fg_bail();
    return elements(t);
}

/* fg_cont once every variable has a value: g's conjuncts from i as
   formulas, then k's. */
static int jit_formulas(GNode *g, int i, Value **s, GCont *k) {
    for (; i < g->n; i++) if (!fg_bool(gform(g->a[i]), s)) return 0;
    return fg_cont(s, k);
}

/* Conjunction g's conjuncts from i, as a node of the generator: the code
   of g's from i its gen, their conjunction its formula, which fg_cont
   tests once every variable has a value. Its gen is the uncompiled
   conjuncts' until the code is loaded. */
typedef struct { Fast f; GNode *g; int i; } JitRest;

static Value *jit_rest_holds(Fast *f, Value **s) {   /* as fg_cont tests them: in order, NULL where one is not a Boolean */
    JitRest *q = (JitRest *)f;
    for (int j = q->i; j < q->g->n; j++) {
        Value *v = RUN(gform(q->g->a[j]));
        if (!v || v->kind != V_BOOL) return NULL;
        if (!v->u.i) return FALSEV;
    }
    return TRUEV;
}

static int jit_rest_gen(GNode *r, Value **s, GCont *k) {
    JitRest *q = (JitRest *)r->f;
    GCont c[q->g->n];
    for (int j = q->g->n - 1; j >= q->i; j--) c[j] = (GCont){q->g->a[j], k, NULL}, k = &c[j];
    return fg_cont(s, k);
}

static GNode *jit_rest(GNode *g, int i) {
    JitRest *q = xcalloc(1, sizeof *q);
    q->f.run = jit_rest_holds, q->g = g, q->i = i;
    GNode *r = gnode(jit_rest_gen, 0);
    r->f = &q->f, r->inst = g->inst;
    return r;
}

/* The nodes the generated code knows, and how many it inlines. */
static int jit_intk(FastFn r) { return r == fr_lt_k || r == fr_le_k || r == fr_gt_k || r == fr_ge_k || r == fr_add_k || r == fr_sub_k; }
static int jit_apply_kind(FastFn r) { return r == fr_apply || r == fr_apply_var || r == fr_apply_var_slot; }

static int jit_known(Fast *f) {
    FastFn r = f->run;
    for (int i = 0; i < f->n; i++) if (!f->a[i] && (r != fr_case || i % 2)) return 0;   /* of a compilation given up; a CASE's OTHER has none */
    if (jit_intk(r) || jit_apply_kind(r) || r == fr_dot || r == fr_dot_slot || r == fr_kept_var) return 1;
    if (r == fr_intop) return f->i == '<' || f->i == 'l' || f->i == '>' || f->i == 'g' || f->i == '+' || f->i == '-' || f->i == '*';
    return r == fr_const || r == fr_var || r == fr_slot || r == fr_and || r == fr_or || r == fr_not || r == fr_implies ||
           r == fr_equiv || r == fr_eq || r == fr_eq_atom || r == fr_if || r == fr_in || r == fr_in_const ||
           r == fr_forall || r == fr_exists || r == fr_except || r == fr_indomain || r == fr_tuple || r == fr_record ||
           r == fr_kept || r == fr_let || r == fr_letdef || r == fr_case || r == fr_choose || r == fr_primed || r == fr_primed_expr || r == fr_filter ||
           (r == fr_eq_except && f->a[1]->run == fr_except && jit_known(f->a[1]));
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
        capjit_built = capjit_built ? 2 * capjit_built : 64;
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

/* Where code goes, its next temporary and label, and the nodes it reads,
   in a table of its own, T, and the generator's, G: so that roots, and
   conjunctions, of the same code share it. */
typedef struct { Buf *b; int tmp, label, nloc, caploc, ngloc, capgloc; Fast **loc; GNode **gloc; } JitOut;

static int jit_ref(JitOut *o, Fast *f) {
    jit_number(f);
    for (int i = 0; i < o->nloc; i++) if (o->loc[i] == f) return i;
    if (o->nloc == o->caploc) o->caploc = o->caploc ? 2 * o->caploc : 16, o->loc = xrealloc(o->loc, sizeof *o->loc * (size_t)o->caploc);
    o->loc[o->nloc] = f;
    return o->nloc++;
}

static int jit_expr(JitOut *o, Fast *f);

/* Key of the function in temporary g, as fast_update finds it, its place
   in x<the key's temporary>; to L<l> where it gives up. */
static int jit_key(JitOut *o, int g, Fast *key, int l) {
    int x = jit_expr(o, key);
    buf_printf(o->b, "if (!t%d || (K(t%d) != %d && K(t%d) != %d) || (MADE(t%d) == %d && K(t%d) != %d) || (K(t%d) == %d && K(t%d) != %d)) goto L%d;\n",
               x, g, V_FCN, g, V_TUPLE, g, MADE_RECORD, x, V_STR, g, V_TUPLE, x, V_INT, l);
    buf_printf(o->b, "static int at%d = -1;\nint x%d = IX(t%d, t%d, &at%d);\nif (x%d < 0) goto L%d;\n", x, x, g, x, x, x, l);
    return x;
}

/* val, with @ the value old: its temporary; to L<l> where it gives up. */
static int jit_at(JitOut *o, Fast *val, const char *old, int l) {
    int a = o->tmp++;
    buf_printf(o->b, "V *a%d = *A->at, *b%d = *A->at_value;\n*A->at = *A->at_value = %s;\n", a, a, old);
    int y = jit_expr(o, val);
    buf_printf(o->b, "*A->at = a%d, *A->at_value = b%d;\nif (!t%d) goto L%d;\n", a, a, y, l);
    return y;
}

/* Code computing f into a new temporary, whose number it returns: NULL
   where the node's FRUN returns NULL. */
static int jit_expr(JitOut *o, Fast *f) {
    Buf *b = o->b;
    int t = o->tmp++, k = jit_ref(o, f);
    FastFn r = f->run;
    if (!jit_known(f)) {
        buf_printf(b, "V *t%d = RUN(%d);\n", t, k);
        return t;
    }
    if (r == fr_const) buf_printf(b, "V *t%d = CV(%d);\n", t, k);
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
        buf_printf(b, "V *t%d = !t%d ? 0 : BOOL((K(t%d) == %d ? I(t%d) == INT64_C(%" PRId64 ") : EQ(t%d, CV(%d))) == %d);\n",
                   t, x, x, c->kind, x, c->u.i, x, jit_ref(o, f->a[1]), !f->i);
    } else if (r == fr_if) {
        int l = o->label++, x = jit_expr(o, f->a[0]);
        buf_printf(b, "V *t%d = 0;\nif (!t%d || K(t%d) != 0) goto L%d;\nif (I(t%d)) {\n", t, x, x, l, x);
        int y = jit_expr(o, f->a[1]);
        buf_printf(b, "t%d = t%d;\n} else {\n", t, y);
        int z = jit_expr(o, f->a[2]);
        buf_printf(b, "t%d = t%d;\n}\nL%d:;\n", t, z, l);
    } else if (r == fr_in) {
        int l = o->label++, x = jit_expr(o, f->a[0]);
        buf_printf(b, "V *t%d = 0;\nif (!t%d) goto L%d;\n", t, x, l);
        int y = jit_expr(o, f->a[1]);
        buf_printf(b, "if (t%d) t%d = BOOL(A->in(t%d, t%d) == %d);\nL%d:;\n", y, t, x, y, !f->i, l);
    } else if (r == fr_forall || r == fr_exists) {   /* as fast_quant: the sets in order, the first name the fastest */
        int l = o->label++, nb = f->n - 1, all = r == fr_forall, q[16];
        buf_printf(b, "V *t%d = 0;\n", t);
        for (int i = 0; i < nb; i++) {
            int x = jit_expr(o, f->a[i]);
            q[i] = o->tmp++;
            buf_printf(b, "if (!t%d) goto L%d;\nV *t%d = A->quant(t%d, %d);\nif (!t%d) goto L%d;\n", x, l, q[i], x, nb == 1, q[i], l);
            buf_printf(b, "if (!N(t%d)) { t%d = BOOL(%d); goto L%d; }\nint i%d = 0;\n", q[i], t, all, l, q[i]);
        }
        buf_puts(b, "for (;;) {\n");
        if (nb == 1) buf_printf(b, "s[%d] = K(t%d) == %d ? INT(LO(t%d) + i%d) : ELEMS(t%d)[i%d];\n", f->slot[0], q[0], V_INTERVAL, q[0], q[0], q[0], q[0]);   /* an interval one by one, its n its size */
        else for (int i = 0; i < nb; i++) buf_printf(b, "s[%d] = ELEMS(t%d)[i%d];\n", f->slot[i], q[i], q[i]);
        int v = jit_expr(o, f->a[nb]);
        buf_printf(b, "if (!t%d || K(t%d) != 0) goto L%d;\nif (I(t%d) != %d) { t%d = t%d; goto L%d; }\n", v, v, l, v, all, t, v, l);
        for (int i = 0; i < nb; i++) buf_printf(b, "if (++i%d < N(t%d)) continue;\ni%d = 0;\n", q[i], q[i], q[i]);
        buf_printf(b, "t%d = BOOL(%d);\ngoto L%d;\n}\nL%d:;\n", t, all, l, l);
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
        buf_printf(b, "t%d = BOOL(A->in(t%d, CV(%d)) == %d);\n}\n", t, x, jit_ref(o, f->a[1]), !f->i);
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
        buf_printf(b, "if (t%d) t%d = AP(T[%d], t%d, t%d);\nL%d:;\n", x, t, k, g, x, l);
    } else if (r == fr_dot || r == fr_dot_slot) {   /* r.a: the field's place kept for the next record */
        int x;
        if (r == fr_dot) x = jit_expr(o, f->a[0]);
        else x = o->tmp++, buf_printf(b, "V *t%d = s[%d];\n", x, f->a[0]->i);
        buf_printf(b, "V *t%d = 0;\nif (t%d && K(t%d) == %d && MADE(t%d) == %d) {\n", t, x, x, V_FCN, x, MADE_RECORD);
        buf_printf(b, "static int at = -1; int i = at;\n");
        buf_printf(b, "if (i < 0 || i >= N(t%d) || KEYS(t%d)[i] != CV(%d)) at = i = A->index(t%d, CV(%d));\n", x, x, k, x, k);
        buf_printf(b, "if (i >= 0) t%d = VALS(t%d)[i];\n}\n", t, x);
    } else if (r == fr_except) {   /* each clause as fast_update: down its keys, @ its value, the functions remade up */
        int l = o->label++, g = jit_expr(o, f->a[0]);
        buf_printf(b, "V *t%d = 0;\nif (!t%d) goto L%d;\n", t, g, l);
        for (int c = 0, i = 1; c < f->i; i += f->slot[c] + 1, c++) {
            int m = f->slot[c], gs[m], xs[m], h = g;
            char old[32];
            for (int d = 0; d < m; d++) {
                gs[d] = h, xs[d] = jit_key(o, h, f->a[i + d], l);
                h = o->tmp++;
                buf_printf(b, "V *t%d = VALS(t%d)[x%d];\n", h, gs[d], xs[d]);
            }
            snprintf(old, sizeof old, "t%d", h);
            int y = jit_at(o, f->a[i + m], old, l);
            for (int d = m - 1; d >= 0; d--) {
                int u = o->tmp++;
                buf_printf(b, "V *t%d = A->update(t%d, x%d, t%d, t%d);\n", u, gs[d], xs[d], xs[d], y);
                y = u;
            }
            g = y;
        }
        buf_printf(b, "t%d = t%d;\nL%d:;\n", t, g, l);
    } else if (r == fr_eq_except) {   /* x = [g EXCEPT ![k] = e]: compared at each key, the new function not made where x has g's keys */
        Fast *u = f->a[1];
        int l = o->label++, x = jit_expr(o, f->a[0]);
        buf_printf(b, "V *t%d = 0;\nif (!t%d) goto L%d;\n", t, x, l);
        int g = jit_expr(o, u->a[0]);
        buf_printf(b, "if (!t%d) goto L%d;\n", g, l);
        int k = jit_key(o, g, u->a[1], l);
        char old[32];
        snprintf(old, sizeof old, "VALS(t%d)[x%d]", g, k);
        int y = jit_at(o, u->a[2], old, l);
        buf_printf(b, "int same%d;\nif (K(t%d) == K(t%d) && N(t%d) == N(t%d) && RANGE(t%d) == RANGE(t%d) && MADE(t%d) == MADE(t%d) && (K(t%d) == %d || SAMEKEYS(t%d, t%d))) {\n",
                   t, x, g, x, g, x, g, x, g, x, V_TUPLE, x, g);
        buf_printf(b, "same%d = 1;\nfor (int i = 0; i < N(t%d) && same%d; i++) { V *a = VALS(t%d)[i], *c = i == x%d ? t%d : VALS(t%d)[i]; same%d = EQ(a, c); }\n",
                   t, x, t, x, k, y, g, t);
        buf_printf(b, "} else same%d = A->eq(t%d, A->update(t%d, x%d, t%d, t%d));\nt%d = BOOL(same%d == %d);\nL%d:;\n", t, x, g, k, k, y, t, t, !f->i, l);
    } else if (r == fr_indomain) {   /* x \in DOMAIN g: by g's keys where x is one, or of their kind */
        int l = o->label++, x = jit_expr(o, f->a[0]);
        buf_printf(b, "V *t%d = 0;\nif (!t%d) goto L%d;\n", t, x, l);
        int g = jit_expr(o, f->a[1]);
        buf_printf(b, "if (!t%d || (K(t%d) != %d && K(t%d) != %d)) goto L%d;\nint in%d;\n", g, g, V_TUPLE, g, V_FCN, l, t);
        buf_printf(b, "if (K(t%d) == %d && K(t%d) == %d) in%d = I(t%d) >= 1 && I(t%d) <= N(t%d);\n", g, V_TUPLE, x, V_INT, t, x, x, g);
        buf_printf(b, "else if (K(t%d) == %d && K(t%d) < %d) {\nint n = N(t%d), i = 0, same = 1;\nV *const *k = KEYS(t%d);\n", g, V_FCN, x, V_MODEL, g, g);
        buf_printf(b, "int64_t j = n && K(k[0]) == K(t%d) ? I(t%d) - I(k[0]) : -1;\n"   /* consecutive keys: the one the search finds */
                      "if (j >= 0 && j < n && K(k[j]) == K(t%d) && I(k[j]) == I(t%d)) in%d = 1;\nelse {\n", x, x, x, x, t);
        buf_printf(b, "for (; i < n; i++) { if (K(k[i]) != K(t%d)) same = 0; else if (I(k[i]) == I(t%d)) break; }\n", x, x);
        buf_printf(b, "in%d = i < n ? 1 : same ? 0 : A->member(t%d, A->domain(t%d));\n}\n", t, x, g);
        buf_printf(b, "} else in%d = A->member(t%d, A->domain(t%d));\nt%d = BOOL(in%d == %d);\nL%d:;\n", t, x, g, t, t, !f->i, l);
    } else if (r == fr_tuple || r == fr_record) {   /* made, then each value in its place */
        int l = o->label++;
        if (r == fr_tuple) buf_printf(b, "V *t%d = A->mk_tuple(%d);\n", t, f->n);
        else buf_printf(b, "V *t%d = A->record(T[%d]);\n", t, k);
        for (int i = 0; i < f->n; i++) {
            int x = jit_expr(o, f->a[i]);
            buf_printf(b, "if (!t%d) { t%d = 0; goto L%d; }\nVALSW(t%d)[%d] = t%d;\n", x, t, l, t, r == fr_tuple ? i : f->slot[i], x);
        }
        buf_printf(b, "L%d:;\n", l);
    } else if (r == fr_primed) {   /* x': NULL until assigned */
        buf_printf(b, "V *t%d = *A->next ? (*A->next)[%d] : 0;\n", t, f->i);
    } else if (r == fr_kept) {   /* the definition's value for this state, else its body, by its run, in slots of its own */
        buf_printf(b, "V *t%d;\nif (STAMP(%d) == *A->stamp) t%d = KEPT(%d);\nelse {\nV *own[%d];\nt%d = RUNS(%d, own);\n", t, k, t, k, f->i + 1, t, jit_ref(o, f->a[0]));
        buf_printf(b, "if (t%d && K(t%d) == 0) STAMP(%d) = *A->stamp, KEPT(%d) = t%d;\n}\n", t, t, k, k, t);
    } else if (r == fr_letdef) {   /* computed where first used, by its run */
        buf_printf(b, "V *t%d = s[%d];\nif (!t%d) t%d = s[%d] = RUN(%d);\n", t, f->i, t, t, f->i, jit_ref(o, f->a[0]));
    } else if (r == fr_let) {
        for (int j = 0; j < f->i; j++) buf_printf(b, "s[%d] = 0;\n", f->slot[j]);
        buf_printf(b, "V *t%d = t%d;\n", t, jit_expr(o, f->a[0]));
    } else if (r == fr_case) {   /* each condition then its value, OTHER's at once; none TRUE, NULL */
        int l = o->label++;
        buf_printf(b, "V *t%d = 0;\n", t);
        for (int i = 0; i + 1 < f->n; i += 2) {
            if (!f->a[i]) {
                buf_printf(b, "t%d = t%d;\ngoto L%d;\n", t, jit_expr(o, f->a[i + 1]), l);
                break;
            }
            int x = jit_expr(o, f->a[i]);
            buf_printf(b, "if (!t%d || K(t%d) != 0) goto L%d;\nif (I(t%d)) {\n", x, x, l, x);
            buf_printf(b, "t%d = t%d;\ngoto L%d;\n}\n", t, jit_expr(o, f->a[i + 1]), l);
        }
        buf_printf(b, "L%d:;\n", l);
    } else if (r == fr_choose) {   /* the first element in its set's order for which P holds; none, NULL */
        int l = o->label++, x = jit_expr(o, f->a[0]), q = o->tmp++;
        buf_printf(b, "V *t%d = 0;\nif (!t%d) goto L%d;\nV *t%d = A->quant(t%d, 0);\nif (!t%d) goto L%d;\n", t, x, l, q, x, q, l);
        buf_printf(b, "for (int i%d = 0; i%d < N(t%d); i%d++) {\ns[%d] = ELEMS(t%d)[i%d];\n", q, q, q, q, f->i, q, q);
        int v = jit_expr(o, f->a[1]);
        buf_printf(b, "if (!t%d || K(t%d) != 0) goto L%d;\nif (I(t%d)) { t%d = ELEMS(t%d)[i%d]; goto L%d; }\n}\nL%d:;\n", v, v, l, v, t, q, q, l, l);
    } else if (r == fr_filter) {   /* over a set held as its elements or an interval; any other the interpreter's */
        int l = o->label++, x = jit_expr(o, f->a[0]);
        buf_printf(b, "V *t%d = 0;\nif (!t%d) goto L%d;\nif (K(t%d) != %d && (K(t%d) != %d || MADE(t%d) == %d)) { t%d = RUN(%d); goto L%d; }\n",
                   t, x, l, x, V_INTERVAL, x, V_SET, x, MADE_HELD, t, jit_ref(o, f->a[2]), l);
        buf_printf(b, "LIST out%d = {0};\nint64_t n%d = K(t%d) == %d ? (HI(t%d) >= LO(t%d) ? HI(t%d) - LO(t%d) + 1 : 0) : N(t%d);\n", t, t, x, V_INTERVAL, x, x, x, x, x);
        buf_printf(b, "for (int64_t j%d = 0; j%d < n%d; j%d++) {\nV *x%d = s[%d] = K(t%d) == %d ? A->mk_int(LO(t%d) + j%d) : ELEMS(t%d)[j%d];\n",
                   t, t, t, t, t, f->i, x, V_INTERVAL, x, t, x, t);
        int p = jit_expr(o, f->a[1]);
        buf_printf(b, "if (!t%d || K(t%d) != 0) goto L%d;\nif (I(t%d)) A->list_add(&out%d, x%d), A->bounded(out%d.n);\n}\nt%d = A->list_set(&out%d);\nL%d:;\n",
                   p, p, l, p, t, t, t, t, t, l);
    } else if (r == fr_primed_expr) {   /* e in the next state, as fast_primed: once it has every value */
        buf_printf(b, "V *t%d = 0;\nint n%d = 0;\nif (*A->next) while (n%d < *A->nvars && (*A->next)[n%d]) n%d++;\n", t, t, t, t, t);
        buf_printf(b, "if (*A->next && n%d == *A->nvars) {\nV **cur%d = *A->cur, **next%d = *A->next;\n", t, t, t);
        buf_printf(b, "*A->cur = next%d, *A->next = 0, (*A->shifted)++, (*A->level)++, (*A->stamp)++;\n", t);
        int y = jit_expr(o, f->a[0]);
        buf_printf(b, "*A->cur = cur%d, *A->next = next%d, (*A->shifted)--, (*A->level)--, (*A->stamp)++;\nt%d = t%d;\n}\n", t, t, t, y);
    }
    return t;
}

/* The generator's conjunctions of a build, numbered, and the nodes their
   code names. */
static GNode **jit_gn;
static int njit_gn, capjit_gn;

static int jit_gnumber(GNode *g) {
    if (njit_gn == capjit_gn) {
        capjit_gn = capjit_gn ? 2 * capjit_gn : 64;
        jit_gn = xrealloc(jit_gn, sizeof *jit_gn * (size_t)capjit_gn);
    }
    jit_gn[njit_gn] = g;
    return njit_gn++;
}

/* Whether g is a conjunction not yet built whose conjuncts it can run. */
static int jit_gen_known(GNode *g) {
    if (g->gen != gn_and || !g->n) return 0;
    for (int i = 0; i < g->n; i++) {
        GNode *c = g->a[i];
        if (!c || (c->gen == gn_assign && !c->x) || (c->gen == gn_kept_all && c->n > 64)) return 0;
    }
    for (int i = 0; i < njit_gn; i++) if (jit_gn[i] == g) return 0;
    return 1;
}

/* The conjunctions in g, each numbered once; not the body of a \E that
   has not looked for its conjuncts to test first (exists_hoist), which
   it finds in a gn_and. */
static void jit_gen_walk(GNode *g, int depth, int body) {
    if (!g || depth > 64) return;
    if (body && jit_gen_known(g)) jit_gnumber(g);
    int n = g->gen == gn_exists || g->gen == gn_forall ? 1 : g->gen == gn_kept_all ? 0 : g->n;   /* a \E's n its names, its body a[0] */
    for (int i = 0; i < n && g->a; i++) jit_gen_walk(g->a[i], depth + 1, g->gen != gn_exists || g->nhoist >= 0);
    jit_gen_walk(g->rest, depth + 1, 1);
}

static int jit_gref(JitOut *o, GNode *g) {
    for (int i = 0; i < o->ngloc; i++) if (o->gloc[i] == g) return i;
    if (o->ngloc == o->capgloc) o->capgloc = o->capgloc ? 2 * o->capgloc : 16, o->gloc = xrealloc(o->gloc, sizeof *o->gloc * (size_t)o->capgloc);
    o->gloc[o->ngloc] = g;
    return o->ngloc++;
}

/* Code testing conjunct c as a formula, as gn_formula: returning 0 where FALSE. */
static void jit_gen_holds(JitOut *o, GNode *c) {
    if (c->f && c->f != &fast_none) {
        int t = jit_expr(o, c->f);
        buf_printf(o->b, "if (!t%d || K(t%d) != 0) A->bail();\nif (!I(t%d)) return 0;\n", t, t, t);
    } else buf_printf(o->b, "if (!A->holds(G[%d], s)) return 0;\n", jit_gref(o, c));
}

/* Code running conjunct c, none of those jit_gen runs, as its gen does:
   going on to next, the conjuncts after it, or giving them to another
   gen as kc. */
static void jit_gen_other(JitOut *o, GNode *c, const char *next, const char *kc) {
    Buf *b = o->b;
    if (c->gen == gn_member) {   /* x' \in S: each element assigned in turn */
        buf_printf(b, "if (SUCC[%d]) {\n", c->var);
        jit_gen_holds(o, c);
        buf_printf(b, "return %s;\n}\n", next);
        int t = jit_expr(o, c->x);
        buf_printf(b, "if (!t%d) A->bail();\nV *e = A->elements(t%d);\n", t, t);
        buf_printf(b, "for (int i = 0; i < N(e); i++) {\nSUCC[%d] = ELEMS(e)[i];\n(*A->assigned)++;\nint r = %s;\nSUCC[%d] = 0;\n(*A->assigned)--;\nif (r) return 1;\n}\nreturn 0;\n",
                   c->var, next, c->var);
    } else if (c->gen == gn_if || c->gen == gn_implies) {   /* the branch its condition picks; =>, the rest where FALSE */
        int t = jit_expr(o, c->x);
        buf_printf(b, "if (!t%d || K(t%d) != 0) A->bail();\nif (I(t%d)) return GEN(%d, %s);\n", t, t, t, jit_gref(o, c->a[0]), kc);
        if (c->gen == gn_if) buf_printf(b, "return GEN(%d, %s);\n", jit_gref(o, c->a[1]), kc);
        else buf_printf(b, "return %s;\n", next);
    } else if (c->gen == gn_or) {   /* each disjunct, up to one that stops */
        for (int i = 0; i < c->n; i++) buf_printf(b, "if (GEN(%d, %s)) return 1;\n", jit_gref(o, c->a[i]), kc);
        buf_puts(b, "return 0;\n");
    } else if (c->gen == gn_exists && c->nhoist >= 0) {   /* the sets, each with elements, the conjuncts hoisted, then each binding as fast_quant orders them */
        int nb = c->n, q[16];
        for (int j = 0; j < nb; j++) {
            int x = jit_expr(o, c->sets[j]);
            q[j] = o->tmp++;
            buf_printf(b, "if (!t%d) A->bail();\nV *t%d = A->quant(t%d, %d);\nif (!t%d) A->bail();\nif (!N(t%d)) return 0;\nint i%d = 0;\n",
                       x, q[j], x, nb == 1, q[j], q[j], q[j]);
        }
        for (int h = 0; h < c->nhoist; h++) jit_gen_holds(o, c->a[0]->a[h]);
        buf_puts(b, "for (;;) {\n");
        if (nb == 1) buf_printf(b, "s[%d] = K(t%d) == %d ? INT(LO(t%d) + i%d) : ELEMS(t%d)[i%d];\n", c->slot[0], q[0], V_INTERVAL, q[0], q[0], q[0], q[0]);
        else for (int j = 0; j < nb; j++) buf_printf(b, "s[%d] = ELEMS(t%d)[i%d];\n", c->slot[j], q[j], q[j]);
        buf_printf(b, "if (GEN(%d, %s)) return 1;\n", jit_gref(o, c->nhoist ? c->rest : c->a[0]), kc);
        for (int j = 0; j < nb; j++) buf_printf(b, "if (++i%d < N(t%d)) continue;\ni%d = 0;\n", q[j], q[j], q[j]);
        buf_puts(b, "return 0;\n}\n");
    } else buf_printf(b, "return GEN(%d, %s);\n", jit_gref(o, c), kc);
}

/* Conjunction g as gn_and, its code in o, named @ for its shape: a
   function of each conjunct, which goes on to the next as fg_cont would
   (@_i the conjuncts from i, @_n k); a@, gn_and_after's; r@_i, a
   conjunct's own gen goes on to as the node of the conjuncts from i. */
static void jit_gen(JitOut *o, GNode *g) {
    Buf *b = o->b;
    int n = g->n, self = jit_gref(o, g);
    for (int i = 0; i <= n; i++) buf_printf(b, "static int g@_%d(void *const *T, void *const *G, V **s, GC *k);\n", i);
    buf_puts(b, "int g@(void *g, V **s, GC *k) {\nreturn g@_0(GT(g), GG(g), s, k);\n}\n");
    buf_puts(b, "int a@(void *g, V **s) {\nreturn g@_1(GT(g), GG(g), s, 0);\n}\n");
    for (int i = 0; i < n; i++) {
        GNode *c = g->a[i];
        char next[64];
        snprintf(next, sizeof next, "g@_%d(T, G, s, k)", i + 1);
        buf_printf(b, "static int g@_%d(void *const *T, void *const *G, V **s, GC *k) {\n", i);
        if (i) buf_printf(b, "if (*A->assigned == *A->nvars) return A->formulas(G[%d], %d, s, k);\n", self, i);
        if (c->gen == gn_formula) {
            jit_gen_holds(o, c);
            buf_printf(b, "return %s;\n", next);
        } else if (c->gen == gn_assign) {   /* x' = e: e assigned to x, or the formula once x has a value */
            buf_printf(b, "if (SUCC[%d]) {\n", c->var);
            jit_gen_holds(o, c);
            buf_printf(b, "return %s;\n}\n", next);
            int t = jit_expr(o, c->x);
            buf_printf(b, "if (!t%d) A->bail();\nSUCC[%d] = t%d;\n(*A->assigned)++;\nint r = %s;\nSUCC[%d] = 0;\n(*A->assigned)--;\nreturn r;\n",
                       t, c->var, t, next, c->var);
        } else if (c->gen == gn_kept_all) {   /* UNCHANGED <<x, ...>>: each kept, or compared once it has a value */
            buf_printf(b, "int set[%d], m = 0, r = 0;\n", c->n);
            for (int j = 0; j < c->n; j++) {
                int v = c->slot[j];
                buf_printf(b, "if (!SUCC[%d]) SUCC[%d] = (*A->cur)[%d], set[m++] = %d;\nelse if (!A->eq((*A->cur)[%d], SUCC[%d])) goto out;\n",
                           v, v, v, v, v, v);
            }
            buf_printf(b, "*A->assigned += m;\nr = %s;\n*A->assigned -= m;\nout:\nwhile (m) SUCC[set[--m]] = 0;\nreturn r;\n", next);
        } else if (i == n - 1 || c->gen == gn_member) jit_gen_other(o, c, next, "k");
        else {   /* the conjuncts after it given to gens as a node of their own */
            int R = jit_gref(o, jit_rest(g, i + 1));
            buf_printf(b, "GC c = {G[%d], k, 0};\n", R);
            jit_gen_other(o, c, next, "&c");
            buf_printf(b, "}\nint r@_%d(void *r, V **s, GC *k) {\nreturn g@_%d(GT(r), GG(r), s, k);\n", i + 1, i + 1);
        }
        buf_puts(b, "}\n");
    }
    buf_printf(b, "static int g@_%d(void *const *T, void *const *G, V **s, GC *k) {\nreturn A->cont(s, k);\n}\n", n);
}

/* Builds and loads the nodes noted since the last time: each known node
   that is not below another (a region's root) becomes a function, and so
   does each conjunction of the generator not built before. */
/* A root, or a conjunction: its code's number, the nodes the code reads. */
typedef struct { Fast *f; GNode *g; int shape, ngloc; Fast **loc; GNode **gloc; } JitUnit;
static void jit_units_free(JitUnit *u, int n) {
    for (int i = 0; i < n; i++) xfree(u[i].loc), xfree(u[i].gloc);
    xfree(u);
}

/* code's number among the shapes, n of them: a new one added, new set. */
static int jit_shape(Buf *shapes, int *n, Buf *code, int *new) {
    int sh = 0;
    while (sh < *n && (shapes[sh].n != code->n || memcmp(shapes[sh].s, code->s, code->n))) sh++;
    *new = sh == *n;
    if (*new) shapes[(*n)++] = *code;
    else xfree(code->s);
    return sh;
}

/* A build cc is making: what loading it changes. */
typedef struct {
    pid_t pid, owner;
    JitUnit *units;
    int nunits;
    char dir[4096], src[4200], lib[4200];
} JitBuild;
static JitBuild *jit_pending;
static int jit_building(void) { return jit_pending != NULL; }
static void jit_files_gone(const char *dir, const char *src, const char *lib);
static void jit_abandon(void);

/* Generates the code of the nodes noted so far and starts cc on it, which
   jit_load then loads. */
static void jit_compile(void) {
    int n = njit_nodes;
    njit_gn = 0;
    for (int a = 0; a < nactions; a++) {
        FastAct *fa = actions[a].fast;
        if (fa && fa != &fast_act_none) jit_gen_walk(fa->root, 0, fa->guarded != 0);   /* a root after guard_find */
    }
    int ngen = njit_gn;   /* the conjunctions built: those numbered after are only named */
    if (!n && !ngen) return;
    jit_built = jit_nodes, njit_built = 0, capjit_built = capjit_nodes;
    jit_nodes = NULL, njit_nodes = capjit_nodes = 0;
    for (jit_index_cap = 64; jit_index_cap < 4 * (size_t)n; jit_index_cap *= 2) {}
    jit_index = xcalloc(jit_index_cap, sizeof *jit_index);
    for (int i = 0; i < n; i++) jit_number(jit_built[i]);
    /* below: 1 where a known node computes it in its own code, 2 where a node calls its run;
       a root, a known node no other computes in its code alone (a node can have more parents than one) */
    char *below = xcalloc((size_t)n, 1);
    for (int i = 0; i < n; i++) {
        Fast *f = jit_built[i];
        int in = jit_known(f) && f->run != fr_apply_var_slot && f->run != fr_dot_slot && f->run != fr_kept_var && f->run != fr_kept && f->run != fr_letdef;
        int from = f->run == fr_apply_var, to = f->run == fr_eq_atom || f->run == fr_in_const || jit_intk(f->run) || f->run == fr_dot ? 1 : f->n;
        for (int c = 0; c < f->n; c++) {
            if (!f->a[c]) continue;   /* OTHER, or of a compilation given up */
            int k = jit_number(f->a[c]);
            if (k < n) below[k] |= in && c >= from && c < to ? 1 : 2;
        }
    }
    Buf b = {0};
    buf_puts(&b, "#include <stdint.h>\ntypedef struct V V;\ntypedef V *(*Fn)(void *, V **);\n");
    buf_puts(&b, "typedef struct GC { void *g; struct GC *next; V **vals; } GC;\ntypedef int (*GenF)(void *, V **, GC *);\n");
    buf_puts(&b, "typedef struct { V **v; int n, cap; } LIST;\n");
    buf_printf(&b, "typedef struct { V *t, *f, ***cur, ***next; int (*eq)(V *, V *); int (*in)(V *, V *); V *(*mk_int)(int64_t); int *wide;\n"
               "  V *(*apply)(void *, V *, V *); int (*index)(V *, V *); V **small; int *assigned, *nvars; V ***succ;\n"
               "  int (*cont)(V **, GC *); int (*holds)(void *, V **); int (*formulas)(void *, int, V **, GC *); void (*bail)(void);\n"
               "  V *(*quant)(V *, int);\n"
               "  V **at, **at_value; V *(*update)(V *, int, V *, V *); int (*member)(V *, V *); V *(*domain)(V *); V *(*mk_tuple)(int);\n"
               "  V *(*record)(void *); V *(*elements)(V *); unsigned *stamp; int *shifted; int64_t *level;\n"
               "  void (*list_add)(LIST *, V *); void (*bounded)(int64_t); V *(*list_set)(LIST *); } Api;\n");
    buf_printf(&b, "static Api *A;\nvoid jit_init(Api *a) { A = a; }\n");
    buf_printf(&b, "#define K(v) (*(const unsigned char *)(v))\n#define I(v) (*(const int64_t *)((const char *)(v) + %zu))\n", offsetof(Value, u.i));
    buf_printf(&b, "#define MADE(v) (((const unsigned char *)(v))[%zu])\n#define N(v) (*(const int *)((const char *)(v) + %zu))\n",
               offsetof(Value, made), offsetof(Value, n));
    buf_printf(&b, "#define KEYS(v) (*(V *const **)((const char *)(v) + %zu))\n#define VALS(v) (*(V *const **)((const char *)(v) + %zu))\n",
               offsetof(Value, u.fcn.keys), offsetof(Value, u.fcn.vals));
    buf_printf(&b, "#define ELEMS(v) (*(V *const **)((const char *)(v) + %zu))\n#define LO(v) (*(const int64_t *)((const char *)(v) + %zu))\n",
               offsetof(Value, u.set.elems), offsetof(Value, u.range.lo));
    buf_printf(&b, "#define HI(v) (*(const int64_t *)((const char *)(v) + %zu))\n", offsetof(Value, u.range.hi));
    buf_printf(&b, "#define RANGE(v) (((const unsigned char *)(v))[%zu])\n#define VALSW(v) (*(V ***)((char *)(v) + %zu))\n",
               offsetof(Value, range), offsetof(Value, u.fcn.vals));
    buf_puts(&b, "#define BOOL(c) ((c) ? A->t : A->f)\n#define RUNS(k, s) ((*(Fn *)T[k])(T[k], s))\n#define RUN(k) RUNS(k, s)\n");
    buf_printf(&b, "#define STAMP(k) (*(unsigned *)((char *)T[k] + %zu))\n#define KEPT(k) (*(V **)((char *)T[k] + %zu))\n#define CV(k) KEPT(k)\n",
               offsetof(Fast, stamp), offsetof(Fast, v));
    buf_printf(&b, "#define TABLE(f) (*(void *const **)((char *)(f) + %zu))\n#define GT(g) (*(void *const **)((char *)(g) + %zu))\n"
               "#define GG(g) (*(void *const **)((char *)(g) + %zu))\n", offsetof(Fast, jt), offsetof(GNode, jt), offsetof(GNode, jg));
    buf_puts(&b, "#define GEN(c, k) ((*(GenF *)G[c])(G[c], s, k))\n#define SUCC (*A->succ)\n");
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
    /* fcn_index of g, a function or tuple, at x: a tuple's; the key at the place it last was, or of consecutive keys; else its own */
    buf_printf(&b, "static inline int IX(V *g, V *x, int *at) {\n"
                   "if (K(g) == %d) return K(x) == %d && I(x) >= 1 && I(x) <= N(g) ? (int)I(x) - 1 : -1;\n"
                   "int n = N(g), i = *at;\nV *const *k = KEYS(g);\n"
                   "if (K(x) <= %d && i >= 0 && i < n && K(k[i]) == K(x) && I(k[i]) == I(x)) return i;\n"
                   "if (n && (K(x) == %d || K(x) == %d) && K(k[0]) == K(x) && (K(x) == %d || K(k[n - 1]) == %d)) {\n"
                   "int64_t j = I(x) - I(k[0]);\nif (j >= 0 && j < n && K(k[j]) == K(x) && I(k[j]) == I(x)) return (int)j;\n}\n"
                   "if ((i = A->index(g, x)) >= 0) *at = i;\nreturn i;\n}\n",
               V_TUPLE, V_INT, V_MODEL, V_INT, V_MODEL, V_INT, V_MODEL);
    /* same_atom_keys */
    buf_printf(&b, "static inline int SAMEKEYS(V *x, V *g) {\nif (KEYS(x) == KEYS(g)) return 1;\n"
                   "for (int i = 0; i < N(x); i++) { V *a = KEYS(x)[i], *b = KEYS(g)[i]; if (a != b && (K(a) != K(b) || K(a) > %d || I(a) != I(b))) return 0; }\n"
                   "return 1;\n}\n", V_MODEL);
    /* each code once, of the roots, or conjunctions, whose code by their own tables is the same: jS, gS */
    JitUnit *units = xcalloc((size_t)(n + ngen), sizeof *units);
    int nunits = 0, nshapes = 0, new;
    Buf *shapes = xcalloc((size_t)(n + ngen), sizeof *shapes);
    for (int i = 0; i < n; i++) {
        Fast *f = jit_built[i];
        if (below[i] == 1 || !jit_known(f) || f->run == fr_const || f->run == fr_var || f->run == fr_slot || f->run == fr_kept) continue;   /* fr_kept's run stays: kept_true tests it */
        Buf code = {0};
        JitOut o = {.b = &code};
        buf_printf(&code, "return t%d;\n", jit_expr(&o, f));
        int sh = jit_shape(shapes, &nshapes, &code, &new);
        if (new) {
            buf_printf(&b, "V *j%d(void *f, V **s) {\nvoid *const *T = TABLE(f);\n", sh);
            buf_add(&b, code.s, code.n);
            buf_puts(&b, "}\n");
        }
        units[nunits++] = (JitUnit){f, NULL, sh, 0, o.loc, NULL};
    }
    xfree(below);
    for (int i = 0; i < ngen; i++) {
        Buf code = {0};
        JitOut o = {.b = &code};
        jit_gen(&o, jit_gn[i]);
        int sh = jit_shape(shapes, &nshapes, &code, &new);
        for (size_t j = 0; new && j < code.n; j++)
            if (code.s[j] == '@') buf_printf(&b, "%d", sh);
            else buf_add(&b, code.s + j, 1);
        units[nunits++] = (JitUnit){NULL, jit_gn[i], sh, o.ngloc, o.loc, o.gloc};
    }
    for (int i = 0; i < nshapes; i++) xfree(shapes[i].s);
    xfree(shapes);
    xfree(jit_gn), xfree(jit_built), xfree(jit_index);
    jit_gn = NULL, capjit_gn = 0, jit_index = NULL, jit_built = NULL;
    if (!nunits) { xfree(units), xfree(b.s); return; }
    /* built in a directory of its own, removed once loaded */
    const char *tmp = getenv("TMPDIR");
    char dir[4096], src[4200], lib[4200];
    snprintf(dir, sizeof dir, "%s/manyan-jit-XXXXXX", tmp && *tmp ? tmp : "/tmp");
    if (mkdtemp(dir)) {
        snprintf(src, sizeof src, "%s/jit.c", dir);
        snprintf(lib, sizeof lib, "%s/jit.so", dir);
        FILE *fp = fopen(src, "w");
        if (fp && fwrite(b.s, 1, b.n, fp) == b.n && !fclose(fp)) {
            const char *cc = getenv("MANYAN_JIT_CC");
            pid_t pid = fork();
            if (pid == 0) {
                execlp(cc && *cc ? cc : "cc", cc && *cc ? cc : "cc", "-O1", "-fPIC", "-shared", "-w", "-o", lib, src, (char *)NULL);
                _exit(127);
            }
            if (pid > 0) {
                xfree(b.s);
                JitBuild *p = jit_pending = xcalloc(1, sizeof *p);
                p->pid = pid, p->owner = getpid(), p->units = units, p->nunits = nunits;
                memcpy(p->dir, dir, sizeof dir), memcpy(p->src, src, sizeof src), memcpy(p->lib, lib, sizeof lib);
                static int registered;
                if (!registered) registered = 1, atexit(jit_abandon);
                return;
            }
        } else if (fp) fclose(fp);
        jit_files_gone(dir, src, lib);
    }
    xfree(b.s), jit_units_free(units, nunits);
    fprintf(stderr, "manyan: -jit: the generated code was not built or loaded; checking without it\n");
}

static void jit_files_gone(const char *dir, const char *src, const char *lib) {
    if (!getenv("MANYAN_JIT_KEEP")) { remove(src), remove(lib), rmdir(dir); }
}

/* At exit, a build still being made: stopped, its files removed, by the
   process that started it. */
static void jit_abandon(void) {
    JitBuild *p = jit_pending;
    jit_pending = NULL;
    if (!p || p->owner != getpid()) return;   /* a worker's copy */
    kill(p->pid, SIGKILL);
    waitpid(p->pid, NULL, 0);
    jit_files_gone(p->dir, p->src, p->lib);
    jit_units_free(p->units, p->nunits), xfree(p);
}

/* The build being made, once cc is done (wait, until it is): its code in
   place of the nodes'. Whether one was loaded. */
static int jit_load(int wait) {
    JitBuild *p = jit_pending;
    int status;
    if (!p || waitpid(p->pid, &status, wait ? 0 : WNOHANG) != p->pid) return 0;
    jit_pending = NULL;
    void *h = WIFEXITED(status) && !WEXITSTATUS(status) ? dlopen(p->lib, RTLD_NOW | RTLD_LOCAL) : NULL;
    jit_files_gone(p->dir, p->src, p->lib);
    JitUnit *u = p->units;
    int n = p->nunits;
    xfree(p);
    void (*init)(JitApi *) = h ? (void (*)(JitApi *))dlsym(h, "jit_init") : NULL;
    if (!init) {
        fprintf(stderr, "manyan: -jit: the generated code was not built or loaded; checking without it\n");
        jit_units_free(u, n);
        return 0;
    }
    JitApi *api = xcalloc(1, sizeof *api);
    *api = (JitApi){TRUEV, FALSEV, &cur_state, &next_state, jit_eq, fast_in, mk_int, &wide_ints, jit_apply, fcn_index, small_ints,
                    &fg_assigned, &nvars, &succ, fg_cont, jit_holds, jit_formulas, fg_bail, jit_quant,
                    &fast_at, &at_value, fcn_update, set_member, fcn_domain, mk_tuple, jit_record, jit_elements,
                    &fast_stamp, &shifted, &cur_level, list_add, jit_bounded, list_set};
    init(api);
    char name[64];
    for (int i = 0; i < n; i++) {   /* each unit's code in place, its tables kept, which the code reads */
        if (u[i].f) {
            snprintf(name, sizeof name, "j%d", u[i].shape);
            FastFn fn = (FastFn)dlsym(h, name);
            if (fn) u[i].f->jt = (void **)u[i].loc, u[i].f->run = fn, u[i].loc = NULL;
            continue;
        }
        GNode *g = u[i].g;
        snprintf(name, sizeof name, "g%d", u[i].shape);
        GenFn fn = (GenFn)dlsym(h, name);
        snprintf(name, sizeof name, "a%d", u[i].shape);
        int (*after)(GNode *, Value **) = (int (*)(GNode *, Value **))dlsym(h, name);
        if (!fn || !after) continue;
        g->jt = (void **)u[i].loc, g->jg = (void **)u[i].gloc;
        for (GNode **r = u[i].gloc; r < u[i].gloc + u[i].ngloc; r++) {   /* its conjuncts' rests first: its code goes on to them */
            JitRest *q = (*r)->gen == jit_rest_gen ? (JitRest *)(*r)->f : NULL;
            if (!q || q->g != g) continue;
            snprintf(name, sizeof name, "r%d_%d", u[i].shape, q->i);
            GenFn rf = (GenFn)dlsym(h, name);
            if (rf) (*r)->jt = g->jt, (*r)->jg = g->jg, (*r)->gen = rf;
        }
        for (int a = 0; a < nactions; a++) {   /* fast_expand's, where the guard holds */
            FastAct *fa = actions[a].fast;
            if (fa && fa->root == g && fa->after) fa->after = after;
        }
        g->gen = fn;
        u[i].loc = NULL, u[i].gloc = NULL;
    }
    jit_units_free(u, n);
    jit_loads++;
    return 1;
}
#else
static void jit_compile(void) {
    if (njit_nodes) fprintf(stderr, "manyan: -jit is not available here; checking without it\n");
    njit_nodes = 0;
}
static int jit_load(int wait) { (void)wait; return 0; }
static int jit_building(void) { return 0; }
static void jit_abandon(void) {}
#endif
