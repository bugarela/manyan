/* Fixed layouts (docs/layout.md): each variable's finite type, from the
   invariants' conjuncts x \in S and x \subseteq S, S a constant set. A
   value of an atom is its rank in the atom's universe, sorted in value
   order; a function over a finite domain is a slot per key; a record a
   slot per field; a subset of an atom a bitset over its universe. */

static Value *constant_value(Expr *e);

enum { LY_ATOM, LY_FCN, LY_REC, LY_SUBSET };
#define LY_ATOM_MAX 65536   /* elements of an atom's universe */
#define LY_SLOTS_MAX 4096   /* keys of a function, elements of a subset's universe */

typedef struct Layout {
    int kind, n;           /* n: the universe's elements, keys, fields, or bits */
    Value *univ;           /* LY_ATOM: its elements, sorted; LY_FCN: its keys */
    Value **names;         /* LY_REC: its fields' names */
    struct Layout **sub;   /* LY_FCN, LY_SUBSET: one; LY_REC: one per field */
    int64_t bits;          /* a value's, packed */
} Layout;

static Layout **layouts;   /* each variable's, NULL if none */
static const char **layout_why;   /* why a variable has none */

static int ly_width(int64_t n) { int b = 0; while (((int64_t)1 << b) < n) b++; return b; }

static Layout *ly_new(int kind, int n) {
    Layout *l = xcalloc(1, sizeof *l);
    l->kind = kind, l->n = n;
    return l;
}

static Layout *ly_atom(Value *s, const char **why) {
    int64_t n = set_size(s);
    if (n < 0 || n > LY_ATOM_MAX) { *why = "a set too large for an atom"; return NULL; }
    Layout *l = ly_new(LY_ATOM, (int)n);
    l->univ = enumerate(s);
    l->bits = ly_width(n);
    return l;
}

static Layout *ly_of(Value *s, const char **why) {
    if (s->kind == V_LAZY && s->lazy == L_FCNSET) {
        int64_t n = set_size(s->u.l.a);
        if (n < 0 || n > LY_SLOTS_MAX) { *why = "a function domain too large"; return NULL; }
        Layout *e = ly_of(s->u.l.b, why);
        if (!e) return NULL;
        Layout *l = ly_new(LY_FCN, (int)n);
        l->univ = enumerate(s->u.l.a);
        l->sub = xcalloc(1, sizeof *l->sub);
        l->sub[0] = e;
        l->bits = n * e->bits;
        return l;
    }
    if (s->kind == V_LAZY && s->lazy == L_RCDSET) {
        Layout *l = ly_new(LY_REC, s->n);
        l->names = s->u.l.names;
        l->sub = xcalloc((size_t)s->n, sizeof *l->sub);
        for (int i = 0; i < s->n; i++) {
            if (!(l->sub[i] = ly_of(s->u.l.names[s->n + i], why))) return NULL;
            l->bits += l->sub[i]->bits;
        }
        return l;
    }
    if (s->kind == V_LAZY && s->lazy == L_SUBSET) {
        Layout *e = ly_atom(s->u.l.a, why);
        if (!e) return NULL;
        if (e->n > LY_SLOTS_MAX) { *why = "a subset of a universe too large"; return NULL; }
        Layout *l = ly_new(LY_SUBSET, e->n);
        l->sub = xcalloc(1, sizeof *l->sub);
        l->sub[0] = e;
        l->bits = e->n;
        return l;
    }
    if (set_is_infinite(s)) { *why = "an infinite set"; return NULL; }
    return ly_atom(s, why);
}

/* x \in S or x \subseteq S, x a variable: S's layout for x. */
static void ly_conjunct(Expr *e, int subset) {
    Expr *x = e->args[0];
    if (x->kind != K_DECL || x->def->kind != D_VAR || x->def->var_index < 0 || layouts[x->def->var_index]) return;
    int i = x->def->var_index;
    Value *s = constant_value(e->args[1]);
    if (!s || !is_set(s)) { layout_why[i] = "a set that is not a constant"; return; }
    EvalState es = eval_save();
    sigjmp_buf here, *was = handler;
    handler = &here;
    if (sigsetjmp(here, 0)) { eval_restore(es); error_reset(); handler = was; layout_why[i] = "a set Manyan cannot enumerate"; return; }
    const char *why = NULL;
    Layout *l = subset ? ly_of(&(Value){.kind = V_LAZY, .lazy = L_SUBSET, .u.l.a = s}, &why) : ly_of(s, &why);
    handler = was;
    eval_restore(es);
    if (l) layouts[i] = l, layout_why[i] = NULL;
    else layout_why[i] = why;
}

static void ly_walk(Expr *e, int depth) {
    if (depth > 64) return;
    if (e->kind == K_AND) for (int i = 0; i < e->n; i++) ly_walk(e->args[i], depth + 1);
    else if (e->kind == K_CALL && e->n == 0 && e->def->kind == D_OP && !e->def->native && e->def->body) ly_walk(e->def->body, depth + 1);
    else if (e->kind == K_IN) ly_conjunct(e, 0);
    else if (e->kind == K_SUBSETEQ) ly_conjunct(e, 1);
}

static void ly_print(Layout *l, Buf *b) {
    switch (l->kind) {
    case LY_ATOM: buf_printf(b, "atom(%d)", l->n); return;
    case LY_SUBSET: buf_printf(b, "subset(%d)", l->n); return;
    case LY_FCN: buf_printf(b, "[%d -> ", l->n); ly_print(l->sub[0], b); buf_printf(b, "]"); return;
    case LY_REC:
        buf_printf(b, "[");
        for (int i = 0; i < l->n; i++) { buf_printf(b, "%s%s: ", i ? ", " : "", S((int)l->names[i]->u.i)); ly_print(l->sub[i], b); }
        buf_printf(b, "]");
        return;
    }
}

/* MANYAN_LAYOUT=print: each variable's layout, and how many have one. */
static void layout_report(void) {
    layouts = xcalloc((size_t)nvars + 1, sizeof *layouts);
    layout_why = xcalloc((size_t)nvars + 1, sizeof *layout_why);
    for (int i = 0; i < nvars; i++) layout_why[i] = "no conjunct x \\in S of an invariant";
    for (int i = 0; i < ninvariants; i++) ly_walk(invariants[i].expr, 0);
    int have = 0;
    int64_t bits = 0;
    for (int i = 0; i < nvars; i++) {
        Buf b = {0};
        if (layouts[i]) ly_print(layouts[i], &b), have++, bits += layouts[i]->bits;
        printf("layout %s: %s%s\n", S(vars[i]->name), layouts[i] ? b.s : "none, ", layouts[i] ? "" : layout_why[i]);
        xfree(b.s);
    }
    printf("layout: %d of %d variables, %lld bits\n", have, nvars, (long long)bits);
}
