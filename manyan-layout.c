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
    /* A value's representation is part of it, as encode writes it: a
       function's tag (a tuple, a function of an interval, another, a
       record) and a set's (an interval or not) are packed with it, a
       function's keys are those of the first one packed, and a value
       whose keys or atoms are written otherwise does not pack. */
    struct LyEnc *keys;    /* LY_FCN, LY_REC: the keys of the first packed that is not a tuple */
    int *perm;             /* LY_REC: the field of each key */
    struct LyEnc *canon;   /* LY_ATOM: each rank's value, encoded, once packed */
    int empty;             /* LY_SUBSET: an empty interval packed, from elo to ehi */
    int64_t elo, ehi;
    /* The hashes fingerprint takes of each rank's value (elem_hash, and the
       word pair_hash mixes as a function's value), or of each key. */
    uint64_t *eh, *xh;     /* LY_ATOM */
    uint64_t *kh;          /* LY_FCN, LY_REC: each slot's key's, in packed order */
} Layout;

typedef struct LyEnc { char *s; int n; } LyEnc;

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
        l->bits = 2 + n * e->bits;
        return l;
    }
    if (s->kind == V_LAZY && s->lazy == L_RCDSET) {
        Layout *l = ly_new(LY_REC, s->n);
        l->names = s->u.l.names;
        l->bits = 2;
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
        l->bits = 1 + e->n;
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

static void layout_infer(void) {
    layouts = xcalloc((size_t)nvars + 1, sizeof *layouts);
    layout_why = xcalloc((size_t)nvars + 1, sizeof *layout_why);
    for (int i = 0; i < nvars; i++) layout_why[i] = "no conjunct x \\in S of an invariant";
    for (int i = 0; i < ninvariants; i++) ly_walk(invariants[i].expr, 0);
}

/* MANYAN_LAYOUT=print: each variable's layout, and how many have one. */
static void layout_report(void) {
    layout_infer();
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

/* ---------------------------------------------------------------- packing */

static Buf ly_buf;

static LyEnc ly_enc(Value *v) {
    Buf b = {0};
    encode(&b, v);
    return (LyEnc){b.s, (int)b.n};
}

static int ly_same(LyEnc e, Value *v) {
    ly_buf.n = 0;
    encode(&ly_buf, v);
    return e.n == (int)ly_buf.n && !memcmp(e.s, ly_buf.s, (size_t)e.n);
}

static void ly_put(uint64_t *w, int64_t *at, int64_t width, uint64_t v) {
    for (int64_t k = 0; k < width; k++, (*at)++) if (v >> k & 1) w[*at >> 6] |= (uint64_t)1 << (*at & 63);
}

static uint64_t ly_get(const uint64_t *w, int64_t *at, int64_t width) {
    uint64_t v = 0;
    for (int64_t k = 0; k < width; k++, (*at)++) if (w[*at >> 6] >> (*at & 63) & 1) v |= (uint64_t)1 << k;
    return v;
}

/* v's rank in atom l, as packed before: -1 if it has none. */
static int ly_rank(Layout *l, Value *v) {
    int lo = 0, hi = l->n - 1;
    while (lo <= hi) {
        int mid = (lo + hi) / 2, c = vcmp(v, l->univ->u.set.elems[mid]);
        if (c == 0) {
            if (!l->canon) l->canon = xcalloc((size_t)l->n, sizeof *l->canon);
            if (!l->canon[mid].s) l->canon[mid] = ly_enc(v);
            else if (!ly_same(l->canon[mid], v)) return -1;
            return mid;
        }
        if (c < 0) hi = mid - 1;
        else lo = mid + 1;
    }
    return -1;
}

static int ly_pack(Layout *l, Value *v, uint64_t *w, int64_t *at) {
    switch (l->kind) {
    case LY_ATOM: {
        int r = ly_rank(l, v);
        if (r < 0) return 0;
        ly_put(w, at, l->bits, (uint64_t)r);
        return 1;
    }
    case LY_SUBSET: {
        int interval = v->kind == V_INTERVAL;
        if (interval && v->u.range.hi < v->u.range.lo) {   /* its bounds are the first one's */
            if (!l->empty) l->empty = 1, l->elo = v->u.range.lo, l->ehi = v->u.range.hi;
            else if (l->elo != v->u.range.lo || l->ehi != v->u.range.hi) return 0;
        }
        if (!interval && !is_set(v)) return 0;
        if (!interval) v = enumerate(v);
        ly_put(w, at, 1, (uint64_t)interval);
        for (int64_t k = 0, n = interval ? v->u.range.hi - v->u.range.lo + 1 : v->n; k < n; k++) {
            int r = ly_rank(l->sub[0], interval ? mk_int(v->u.range.lo + k) : v->u.set.elems[k]);
            if (r < 0) return 0;
            w[(*at + r) >> 6] |= (uint64_t)1 << ((*at + r) & 63);
        }
        *at += l->n;
        return 1;
    }
    default: {
        if ((v->kind != V_FCN && v->kind != V_TUPLE) || v->n != l->n) return 0;
        int tag = v->kind == V_TUPLE || v->n == 0 ? 0 : v->range && v->made != MADE_RECORD ? 1 : v->made == MADE_RECORD ? 3 : 2;   /* of "TNFR" */
        if (tag == 0 && l->kind == LY_REC) return 0;
        if (tag && !l->keys) {
            if (l->kind == LY_REC) {
                l->perm = xcalloc((size_t)l->n, sizeof *l->perm);
                for (int j = 0; j < l->n; j++) {
                    int f = 0;
                    while (f < l->n && !veq(l->names[f], v->u.fcn.keys[j])) f++;
                    if (f == l->n) return 0;
                    l->perm[j] = f;
                }
            }
            l->keys = xcalloc((size_t)l->n, sizeof *l->keys);
            for (int j = 0; j < l->n; j++) l->keys[j] = ly_enc(v->u.fcn.keys[j]);
        } else if (tag) for (int j = 0; j < l->n; j++) if (!ly_same(l->keys[j], v->u.fcn.keys[j])) return 0;
        ly_put(w, at, 2, (uint64_t)tag);
        for (int j = 0; j < l->n; j++)
            if (!ly_pack(l->kind == LY_FCN ? l->sub[0] : l->sub[l->perm[j]], v->u.fcn.vals[j], w, at)) return 0;
        return 1;
    }
    }
}

/* The value packed at *at, as encode writes it. */
static void ly_emit(Layout *l, const uint64_t *w, int64_t *at, Buf *b) {
    switch (l->kind) {
    case LY_ATOM: {
        LyEnc e = l->canon[ly_get(w, at, l->bits)];
        buf_add(b, e.s, (size_t)e.n);
        return;
    }
    case LY_SUBSET: {
        int interval = (int)ly_get(w, at, 1), n = 0, lo = -1, hi = -1;
        for (int r = 0; r < l->n; r++)
            if (w[(*at + r) >> 6] >> ((*at + r) & 63) & 1) n++, hi = r, lo = lo < 0 ? r : lo;
        if (interval) {
            put_tagged(b, 'I', n ? l->sub[0]->univ->u.set.elems[lo]->u.i : l->elo);
            put_int(b, n ? l->sub[0]->univ->u.set.elems[hi]->u.i : l->ehi);
            *at += l->n;
            return;
        }
        put_tagged(b, 'S', n);
        for (int r = 0; r < l->n; r++)
            if (w[(*at + r) >> 6] >> ((*at + r) & 63) & 1) buf_add(b, l->sub[0]->canon[r].s, (size_t)l->sub[0]->canon[r].n);
        *at += l->n;
        return;
    }
    default: {
        char tag = "TNFR"[ly_get(w, at, 2)];
        put_tagged(b, tag, l->n);
        for (int j = 0; j < l->n; j++) {
            if (tag != 'T') buf_add(b, l->keys[j].s, (size_t)l->keys[j].n);
            ly_emit(l->kind == LY_FCN ? l->sub[0] : l->sub[l->perm[j]], w, at, b);
        }
    }
    }
}

/* elem_hash of the value packed at *at, and in *x the word pair_hash mixes
   for it as a function's value, from tables: as fingerprint hashes the
   value, whatever its representation. */
static uint64_t ly_hash(Layout *l, const uint64_t *w, int64_t *at, uint64_t *x) {
    uint64_t sum = 0, h;
    switch (l->kind) {
    case LY_ATOM: {
        if (!l->eh) {
            l->eh = xmalloc(sizeof(uint64_t) * (size_t)(l->n + 1)), l->xh = xmalloc(sizeof(uint64_t) * (size_t)(l->n + 1));
            for (int r = 0; r < l->n; r++) {
                Value *v = l->univ->u.set.elems[r];
                l->eh[r] = elem_hash(v), l->xh[r] = v->kind <= V_MODEL ? atom_word(v->kind, v->u.i) : value_hash(v);
            }
        }
        uint64_t r = ly_get(w, at, l->bits);
        *x = l->xh[r];
        return l->eh[r];
    }
    case LY_SUBSET: {
        Layout *e = l->sub[0];
        uint64_t n = 0, y;
        (*at)++;   /* an interval or not: they hash alike */
        for (int r = 0; r < l->n; r++)
            if (w[(*at + r) >> 6] >> ((*at + r) & 63) & 1) {
                int64_t a = 0;
                uint64_t one = (uint64_t)r;
                sum += ly_hash(e, &one, &a, &y), n++;
            }
        *at += l->n;
        return *x = fmix(sum ^ (0x05 | n << 8));
    }
    default: {
        *at += 2;   /* a tuple or a function: they hash alike */
        if (!l->kh) {
            l->kh = xmalloc(sizeof(uint64_t) * (size_t)(l->n + 1));
            for (int j = 0; j < l->n; j++) l->kh[j] = elem_hash(l->kind == LY_FCN ? l->univ->u.set.elems[j] : l->names[l->perm[j]]);
        }
        for (int j = 0; j < l->n; j++) {
            uint64_t y;
            ly_hash(l->kind == LY_FCN ? l->sub[0] : l->sub[l->perm[j]], w, at, &y);
            sum += wymix(l->kh[j] ^ 0x8ebc6af09c88c6e3ULL, y ^ 0x589965cc75374cc3ULL);
        }
        h = fmix(sum ^ (0x06 | (uint64_t)l->n << 8));
        return *x = h;
    }
    }
}

/* MANYAN_LAYOUT=check: each state stored packed and unpacked again, which
   must give what encode gives; counted, and reported as the search ends. */
static int layout_checking;
static long ly_checked, *ly_misses, *ly_wrong, *ly_badhash;

static void layout_check(Value **st) {
    if (!ly_misses) ly_misses = xcalloc((size_t)nvars + 1, sizeof *ly_misses), ly_wrong = xcalloc((size_t)nvars + 1, sizeof *ly_wrong), ly_badhash = xcalloc((size_t)nvars + 1, sizeof *ly_badhash);
    ly_checked++;
    Buf got = {0}, want = {0};
    for (int i = 0; i < nvars; i++) {
        Layout *l = layouts[i];
        if (!l) continue;
        uint64_t *w = xcalloc((size_t)(l->bits + 64) / 64, sizeof *w);
        int64_t at = 0;
        EvalState es = eval_save();
        sigjmp_buf here, *was = handler;
        int silent = silent_errors, ok;
        handler = &here, silent_errors = 1;
        if (sigsetjmp(here, 0)) { eval_restore(es); error_reset(); ok = 0; }
        else ok = ly_pack(l, st[i], w, &at);
        handler = was, silent_errors = silent;
        if (!ok) ly_misses[i]++;
        else {
            got.n = want.n = 0;
            at = 0;
            ly_emit(l, w, &at, &got);
            encode(&want, st[i]);
            if (got.n != want.n || memcmp(got.s, want.s, got.n)) ly_wrong[i]++;
            uint64_t y;
            at = 0;
            if (ly_hash(l, w, &at, &y) != elem_hash(st[i])) ly_badhash[i]++;
        }
        xfree(w);
    }
    xfree(got.s);
    xfree(want.s);
}

static void layout_check_report(void) {
    fprintf(stderr, "layout check: %ld states\n", ly_checked);
    for (int i = 0; i < nvars; i++)
        if (layouts[i]) fprintf(stderr, "layout check %s: %ld not packed, %ld unpacked wrong, %ld hashed wrong\n", S(vars[i]->name),
                                ly_misses ? ly_misses[i] : 0, ly_wrong ? ly_wrong[i] : 0, ly_badhash ? ly_badhash[i] : 0);
}

/* MANYAN_LAYOUT=store: a value packed into the store as 'P', its variable
   and its layout's bytes; read back as the encoding it unpacks to. */
static int ly_store(Buf *b, int i, Value *v) {
    Layout *l = layouts[i];
    if (!l) return 0;
    size_t bytes = (size_t)(l->bits + 7) / 8;
    uint64_t *w = xcalloc((bytes + 7) / 8 + 1, sizeof *w);
    int64_t at = 0;
    EvalState es = eval_save();
    sigjmp_buf here, *was = handler;
    int silent = silent_errors, ok;
    handler = &here, silent_errors = 1;
    if (sigsetjmp(here, 0)) { eval_restore(es); error_reset(); ok = 0; }
    else ok = ly_pack(l, v, w, &at);
    handler = was, silent_errors = silent;
    if (ok) {
        put_tagged(b, 'P', i);
        buf_add(b, (const char *)w, bytes);
    }
    xfree(w);
    return ok;
}

static Buf ly_unpacking;

static const char *ly_unpacked(const char **p) {
    (*p)++;
    Layout *l = layouts[get_int(p)];
    size_t bytes = (size_t)(l->bits + 7) / 8;
    uint64_t *w = xcalloc((bytes + 7) / 8 + 1, sizeof *w);
    memcpy(w, *p, bytes);
    *p += bytes;
    int64_t at = 0;
    ly_unpacking.n = 0;
    ly_emit(l, w, &at, &ly_unpacking);
    xfree(w);
    return ly_unpacking.s;
}
