/* Fixed layouts (docs/layout.md): each variable's finite type, from the
   invariants' conjuncts x \in S and x \subseteq S, S a constant set. A
   value of an atom is its rank in the atom's universe, sorted in value
   order; a function over a finite domain is a slot per key; a record a
   slot per field; a subset of an atom a bitset over its universe. */

static Value *constant_value(Expr *e);
static Value *kept_for_good(Value *v);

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
    struct LyIds *ids;     /* LY_ATOM: its ranks' ids and its ids' ranks, once lowered code runs */
    int *kslot, nkslot;    /* LY_FCN: the slot of each id class + 1, -1 none, 0 not yet known */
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
    for (int a = 0; a < nactions; a++) printf("layout action %d: %s, kind %d\n", a, pretty(action_value(a)), actions[a].e->kind);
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

/* v's width bits (at most 64) or'ed in at *at, and *at past them; the
   words have one more after the last bit. */
static void ly_put(uint64_t *w, int64_t *at, int64_t width, uint64_t v) {
    if (!width) return;
    if (width < 64) v &= ((uint64_t)1 << width) - 1;
    int64_t i = *at >> 6, s = *at & 63;
    w[i] |= v << s;
    if (s && s + width > 64) w[i + 1] |= v >> (64 - s);
    *at += width;
}

static uint64_t ly_get(const uint64_t *w, int64_t *at, int64_t width) {
    if (!width) return 0;
    int64_t i = *at >> 6, s = *at & 63;
    uint64_t v = w[i] >> s;
    if (s && s + width > 64) v |= w[i + 1] << (64 - s);
    *at += width;
    return width < 64 ? v & (((uint64_t)1 << width) - 1) : v;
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
static void ly_atom_hashes(Layout *l) {
    if (l->eh) return;
    l->eh = xmalloc(sizeof(uint64_t) * (size_t)(l->n + 1)), l->xh = xmalloc(sizeof(uint64_t) * (size_t)(l->n + 1));
    for (int r = 0; r < l->n; r++) {
        Value *v = l->univ->u.set.elems[r];
        l->eh[r] = elem_hash(v), l->xh[r] = v->kind <= V_MODEL ? atom_word(v->kind, v->u.i) : value_hash(v);
    }
}

/* The sum of the hashes of the elements of a subset of l, its bits from
   at, and their number in *n: of those set in w and not in minus, if any. */
static uint64_t ly_bits_sum(Layout *l, const uint64_t *w, const uint64_t *minus, int64_t at, uint64_t *n) {
    Layout *e = l->sub[0];
    ly_atom_hashes(e);
    uint64_t sum = 0;
    *n = 0;
    for (int64_t p = at, end = at + l->n; p < end;) {
        int64_t i = p >> 6, s = p & 63;
        uint64_t word = w[i] & ~(minus ? minus[i] : 0);
        word >>= s;
        int64_t left = end - p;
        if (left < 64 - s) word &= ((uint64_t)1 << left) - 1;
        while (word) {
            int b = __builtin_ctzll(word);
            sum += e->eh[p - at + b], ++*n;
            word &= word - 1;
        }
        p += 64 - s;
    }
    return sum;
}

static uint64_t ly_hash(Layout *l, const uint64_t *w, int64_t *at, uint64_t *x) {
    uint64_t sum = 0, h;
    switch (l->kind) {
    case LY_ATOM: {
        ly_atom_hashes(l);
        uint64_t r = ly_get(w, at, l->bits);
        *x = l->xh[r];
        return l->eh[r];
    }
    case LY_SUBSET: {
        uint64_t n;
        sum = ly_bits_sum(l, w, NULL, *at + 1, &n);   /* an interval or not: they hash alike */
        *at += 1 + l->n;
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
static const uint64_t *ly_emit_words;   /* the successor next_emit is given, packed, and its values */
static Value **ly_emit_vals;
static int *ly_woff;   /* each variable's first word in a state's */

static int ly_store(Buf *b, int i, Value *v) {
    Layout *l = layouts[i];
    if (!l) return 0;
    size_t bytes = (size_t)(l->bits + 7) / 8;
    if (ly_emit_vals && ly_emit_vals[i] == v) {   /* a lowered action's successor: its words */
        put_tagged(b, 'P', i);
        buf_add(b, (const char *)(ly_emit_words + ly_woff[i]), bytes);
        return 1;
    }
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

/* A packed value's values, kept as interned values are, in ids_arena until
   it lets them go: by the variable and the bytes. */
typedef struct { uint64_t h; uint32_t off, len; int var; Value *v; } LyKept;
static LyKept *ly_kept;
static size_t ly_capkept, ly_nkept;
static Buf ly_kept_bytes;
static unsigned ly_kept_resets;

static Value *ly_kept_value(int var, const char *bytes, size_t n) {
    if (!ly_kept || ly_kept_resets != scratch_resets) {
        if (!ly_kept) ly_capkept = 4096, ly_kept = xcalloc(ly_capkept, sizeof *ly_kept);
        else memset(ly_kept, 0, sizeof *ly_kept * ly_capkept);
        ly_nkept = 0, ly_kept_bytes.n = 0, ly_kept_resets = scratch_resets;
    }
    uint64_t h = (uint64_t)var * 0x9e3779b97f4a7c15ULL;
    for (size_t i = 0; i < n; i++) h = (h ^ (unsigned char)bytes[i]) * 0x100000001b3ULL;
    h = fmix(h) | 1;
    size_t j = h & (ly_capkept - 1);
    for (; ly_kept[j].h; j = (j + 1) & (ly_capkept - 1))
        if (ly_kept[j].h == h && ly_kept[j].var == var && ly_kept[j].len == n && !memcmp(ly_kept_bytes.s + ly_kept[j].off, bytes, n)) return ly_kept[j].v;
    Layout *l = layouts[var];
    uint64_t *w = xcalloc((n + 7) / 8 + 1, sizeof *w);
    memcpy(w, bytes, n);
    int64_t at = 0;
    ly_unpacking.n = 0;
    ly_emit(l, w, &at, &ly_unpacking);
    xfree(w);
    const char *q = ly_unpacking.s;
    Arena *saved = arena;
    arena = &ids_arena;
    Value *v = decode(&q);
    arena = saved;
    if ((ly_nkept + 1) * 2 > ly_capkept) {   /* grown, its entries put again */
        size_t cap = ly_capkept * 2;
        LyKept *t = xcalloc(cap, sizeof *t);
        for (size_t i = 0; i < ly_capkept; i++)
            if (ly_kept[i].h) {
                size_t k = ly_kept[i].h & (cap - 1);
                while (t[k].h) k = (k + 1) & (cap - 1);
                t[k] = ly_kept[i];
            }
        xfree(ly_kept);
        ly_kept = t, ly_capkept = cap;
        for (j = h & (cap - 1); ly_kept[j].h; j = (j + 1) & (cap - 1)) {}
    }
    ly_kept[j] = (LyKept){h, (uint32_t)ly_kept_bytes.n, (uint32_t)n, var, v};
    buf_add(&ly_kept_bytes, bytes, n);
    ly_nkept++;
    return v;
}

static Value *ly_unpacked_kept(const char **p) {
    (*p)++;
    int var = (int)get_int(p);
    size_t bytes = (size_t)(layouts[var]->bits + 7) / 8;
    Value *v = ly_kept_value(var, *p, bytes);
    *p += bytes;
    return v;
}

/* ---------------------------------------------------------------- lowered actions */

/* MANYAN_LAYOUT=lower: an action whose every part lowers runs on the
   state's packed words and writes its successors' (docs/layout.md). */
static int layout_lowering;

/* Ids: the values lowered code handles, interned once and for good, each
   as it is written (an encoding), with the class of the value it is: two
   ids are equal as values when their classes are. */
static Value **lid_v;
static int *lid_cls, lid_n, lid_cap;
static int *lid_enc, *lid_val;   /* open addressing, id + 1: by encoding, by value */
static size_t lid_size;
static Buf lid_buf;

static int lid_veq(Value *a, Value *b) {
    EvalState es = eval_save();
    sigjmp_buf here, *was = handler;
    int silent = silent_errors, r;
    handler = &here, silent_errors = 1;
    if (sigsetjmp(here, 0)) { eval_restore(es); error_reset(); r = 0; }
    else r = veq(a, b);
    handler = was, silent_errors = silent;
    return r;
}

static uint64_t lid_enc_hash(Value *v) {
    lid_buf.n = 0;
    encode(&lid_buf, v);
    uint64_t h = 0;
    for (size_t i = 0; i < lid_buf.n; i++) h = (h ^ (unsigned char)lid_buf.s[i]) * 0x100000001b3ULL;
    return fmix(h);
}

static int lid_same_enc(int id) {   /* id's encoding is lid_buf's */
    Buf b = {0};
    encode(&b, lid_v[id]);
    int r = b.n == lid_buf.n && !memcmp(b.s, lid_buf.s, b.n);
    xfree(b.s);
    return r;
}

static void lid_put(int *tab, uint64_t h, int id) {
    size_t j = h & (lid_size - 1);
    while (tab[j]) j = (j + 1) & (lid_size - 1);
    tab[j] = id + 1;
}

static int lid(Value *v);

/* The id of the value encoded as the n bytes at b. */
static int lid_encoded(const char *b, size_t n) {
    uint64_t h = 0;
    for (size_t i = 0; i < n; i++) h = (h ^ (unsigned char)b[i]) * 0x100000001b3ULL;
    h = fmix(h);
    if (lid_size)
        for (size_t j = h & (lid_size - 1); lid_enc[j]; j = (j + 1) & (lid_size - 1)) {
            lid_buf.n = 0;
            encode(&lid_buf, lid_v[lid_enc[j] - 1]);
            if (lid_buf.n == n && !memcmp(lid_buf.s, b, n)) return lid_enc[j] - 1;
        }
    const char *q = b;
    Arena *saved = arena;
    arena = &perm_arena;
    Value *v = decode(&q);
    arena = saved;
    return lid(v);
}

static int lid_guarded(Value *v);
static sigjmp_buf *ly_fail_to;
static _Noreturn void ly_fail_at(int line);

/* v's id, interned if it is not yet; what lowered code cannot intern (a
   lazy value too large to write, say) fails it. */
static int lid(Value *v) {
    EvalState es = eval_save();
    sigjmp_buf here, *was = handler;
    int silent = silent_errors;
    volatile int id = -1;
    handler = &here, silent_errors = 1;
    if (sigsetjmp(here, 0)) eval_restore(es), error_reset();
    else id = lid_guarded(v);
    handler = was, silent_errors = silent;
    if (id < 0) ly_fail_at(__LINE__);
    return id;
}

static int lid_guarded(Value *v) {
    if ((size_t)(lid_n + 1) * 2 > lid_size) {
        size_t size = lid_size ? lid_size * 2 : 1024;
        xfree(lid_enc), xfree(lid_val);
        lid_enc = xcalloc(size, sizeof(int)), lid_val = xcalloc(size, sizeof(int));
        lid_size = size;
        for (int i = 0; i < lid_n; i++) {
            lid_put(lid_enc, lid_enc_hash(lid_v[i]), i);
            if (lid_cls[i] == i) lid_put(lid_val, value_hash(lid_v[i]), i);
        }
    }
    uint64_t h = lid_enc_hash(v);
    for (size_t j = h & (lid_size - 1); lid_enc[j]; j = (j + 1) & (lid_size - 1))
        if (lid_same_enc(lid_enc[j] - 1)) return lid_enc[j] - 1;
    if (lid_n == lid_cap) lid_cap = lid_cap ? 2 * lid_cap : 256, lid_v = xrealloc(lid_v, sizeof(Value *) * (size_t)lid_cap), lid_cls = xrealloc(lid_cls, sizeof(int) * (size_t)lid_cap);
    Arena *saved = arena;
    arena = &perm_arena;
    Value *kept = kept_for_good(v);
    arena = saved;
    uint64_t vh = value_hash(kept);   /* what may fail, before it is interned */
    int id = lid_n++, cls = -1;
    lid_v[id] = kept;
    for (size_t j = vh & (lid_size - 1); lid_val[j] && cls < 0; j = (j + 1) & (lid_size - 1))
        if (lid_veq(lid_v[lid_val[j] - 1], kept)) cls = lid_val[j] - 1;
    lid_cls[id] = cls < 0 ? id : cls;
    lid_put(lid_enc, h, id);
    if (cls < 0) lid_put(lid_val, vh, id);
    return id;
}

/* For an atom layout: the id of each rank's value as packed, and each id
   class's rank (-1 none), and whether an id may be packed at its rank (its
   encoding is the rank's). */
typedef struct LyIds { int *rid, *rank, *ok; int n; } LyIds;
static LyIds *ly_ids_of(Layout *l);

/* The lowered tree. A node is of a type: a Boolean, an integer, an id, or
   a place, a part of a state's packed words (a layout and where it
   starts), of the state or of its successor. */
enum { LT_B, LT_I, LT_ID, LT_P };
enum {
    LN_CONST, LN_SLOT, LN_VAR, LN_APPLY, LN_FIELD, LN_READ, LN_DOT, LN_TOINT,
    LN_NOT, LN_AND, LN_OR, LN_IMPLIES, LN_EQ, LN_NEQ, LN_INT, LN_IN, LN_INSET,
    LN_EXISTS, LN_FORALL, LN_IF, LN_EVAL,
    /* what SN_ASSIGN gives its variable, other than a place of its layout
       or an id: an EXCEPT of a place (the place, then each clause's path in
       the successor, from LN_TARGET, and its value), a subset with ids added */
    LN_EXCEPT, LN_WITH, LN_TARGET
};
/* An action lowered: the generator's ways (gen_untracked) over statements,
   in its order. A statement is an Ln of these. */
enum { SN_AND = 64, SN_OR, SN_EXISTS, SN_IF, SN_IMPLIES, SN_GUARD, SN_ASSIGN, SN_UNCHANGED };

typedef struct Ln Ln;
struct Ln {
    short op, t;
    char intop, next;    /* LN_INT: the operator; LN_VAR: of the successor */
    int n;
    Ln **a;
    int64_t k;           /* LN_CONST: the value; LN_SLOT: its slot; LN_VAR: the variable; LN_FIELD, LN_DOT: the field's name */
    Layout *l;           /* a place's layout */
    int *dom, ndom;      /* LN_EXISTS, LN_FORALL over a constant set, LN_INSET: its ids' classes (LN_INSET: a bitmap by class) */
    int slot;            /* LN_EXISTS, LN_FORALL: the bound slot */
    int *tab, ntab;      /* LN_DOT: id -> id + 1, 0 unknown, -1 none */
    Expr *e;             /* LN_EVAL: the expression, in c, its inputs a[i] bound to defs[i] */
    Ctx c;
    Def **defs;
    struct LyMemo *memo;
    /* SN_EXISTS, LN_EXISTS, LN_FORALL over a subset: the first conjuncts of
       its body that read only its bound name, and for each element, by
       rank, whether they are known to hold, or not to */
    Ln **filt;
    int nfilt;
    uint64_t *fyes, *fno;
};

/* A failure lowering, or running lowered code: the action is not
   lowered, or the state's action is left to the engine. */
static int ly_fail_line, ly_fail_kind;   /* where the last failure was, and of what kind of expression, to report */
static _Noreturn void ly_fail_at(int line) { ly_fail_line = line; siglongjmp(*ly_fail_to, 1); }
#define ly_fail() ly_fail_at(__LINE__)

/* A name lowered code binds: a bound slot's, or a parameter's, with its
   argument (e in c and env), which may be an action. */
typedef struct LyEnv { Def *d; Ln *n; struct LyEnv *next; Expr *e; Ctx c; struct LyEnv *env; } LyEnv;
static int ly_nslots;

static Ln *ln_new(int op, int t, int n) {
    Ln *x = xcalloc(1, sizeof *x);
    x->op = (short)op, x->t = (short)t, x->n = n;
    if (n) x->a = xcalloc((size_t)n, sizeof *x->a);
    return x;
}

static Ln *ln_const(int t, int64_t k) { Ln *x = ln_new(LN_CONST, t, 0); x->k = k; return x; }

static Ln *ln_value(Value *v) {
    if (v->kind == V_BOOL) return ln_const(LT_B, v->u.i);
    return ln_const(LT_ID, lid(v));
}

/* ---- lowering expressions */

static Ln *ly_lower(Expr *e, Ctx c, LyEnv *env);
static void ly_filter(Ln *q, Ln **conj, int n, int stmt);

/* Whether e reads no state, nor any name bound to what does, and which
   of env's names it reads: an expression the engine computes from those
   alone (LN_EVAL), whose value a cache can keep. */
static int ly_free(Expr *e, Ctx c, LyEnv *env, LyEnv **in, int depth) {
    if (!e) return 1;
    if (depth > 64) return 0;
    switch (e->kind) {
    case K_DECL: return e->def->kind == D_CONST;
    case K_BOUND: {
        for (LyEnv *p = env; p; p = p->next)
            if (p->d == e->def) {
                LyEnv *q;
                for (q = *in; q && q->d != e->def; q = q->next) {}
                if (!q) { q = xcalloc(1, sizeof *q); *q = (LyEnv){.d = p->d, .n = p->n, .next = *in}; *in = q; }
                return 1;
            }
        Env *b = env_find(c.env, e->def);
        return !b || (b->v && !b->stateful);   /* bound within e, or to a value */
    }
    case K_CALL: {
        Def *d = e->def;
        if (d->replacement || d->kind != D_OP || d->local || (d->native && impure_native(d))) return 0;
        if (d->kind == D_OP && !d->native && (d->recursive || !d->body || !ly_free(d->body, c, env, in, depth + 1))) return 0;
        break;
    }
    case X_NUM: case X_STR: case X_BOOL: case X_SETENUM: case X_TUPLE: case X_RECORD: case X_RCDSET: case X_FCNSET:
    case X_FCN: case X_APPLY: case X_DOT: case X_EXCEPT: case X_FILTER: case X_MAP: case X_FORALL: case X_EXISTS:
    case X_CHOOSE: case X_IF: case X_CASE: case K_BOOLEAN: case K_STRINGSET: case K_AND: case K_OR: case K_NOT:
    case K_IMPLIES: case K_EQUIV: case K_EQ: case K_NEQ: case K_IN: case K_NOTIN: case K_CUP: case K_CAP:
    case K_SETMINUS: case K_SUBSETEQ: case K_SUBSET: case K_UNION: case K_DOMAIN: case K_TIMES:
        break;
    default:
        return 0;
    }
    for (int i = 0; i < e->n; i++) if (!ly_free(e->args[i], c, env, in, depth + 1)) return 0;
    for (int i = 0; i < e->nb; i++) if (!ly_free(e->bounds[i].set, c, env, in, depth + 1)) return 0;
    if (e->kind == X_EXCEPT) for (int i = 0; i < e->n - 1; i++) for (int j = 0; j < e->paths[i].n; j++) if (!ly_free(e->paths[i].keys[j], c, env, in, depth + 1)) return 0;
    return 1;
}

static int ly_boolean_kind(Expr *e) {
    switch (e->kind) {
    case X_BOOL: case K_EQ: case K_NEQ: case K_IN: case K_NOTIN: case K_AND: case K_OR: case K_NOT: case K_IMPLIES: case K_EQUIV:
    case X_EXISTS: case X_FORALL: case K_SUBSETEQ: return 1;
    case K_CALL: return e->def->intop == '<' || e->def->intop == 'l' || e->def->intop == '>' || e->def->intop == 'g';
    default: return 0;
    }
}

static Ln *ly_val(Ln *x);

/* e, of a kind that computes each of its arguments, computed by the
   engine from them, each lowered: e with its arguments bound names. */
static Ln *ly_shallow(Expr *e, Ctx c, LyEnv *env) {
    switch (e->kind) {
    case X_RECORD: case X_TUPLE: case X_SETENUM: case X_APPLY: case X_DOT: case K_CUP: case K_CAP: case K_SETMINUS:
    case K_DOMAIN: case K_SUBSET: case K_UNION: case K_TIMES:
        break;
    case K_CALL:
        if (e->def->replacement || !e->def->native || e->def->lazy || impure_native(e->def)) ly_fail_kind = 1000 + e->def->kind, ly_fail();
        break;
    default:
        ly_fail_kind = e->kind, ly_fail();
    }
    if (e->n > 15) ly_fail();
    Ln *x = ln_new(LN_EVAL, ly_boolean_kind(e) ? LT_B : LT_ID, e->n);
    Expr *s = xcalloc(1, sizeof *s);
    *s = *e;
    s->fixed = 0, s->pure = 0, s->apure = 0, s->nanames = 0, s->anames = NULL, s->value = NULL, s->fast = NULL, s->fast_fcn = NULL;
    s->args = xcalloc((size_t)e->n + 1, sizeof *s->args);
    x->defs = xcalloc((size_t)e->n + 1, sizeof *x->defs);
    for (int i = 0; i < e->n; i++) {
        x->a[i] = ly_val(ly_lower(e->args[i], c, env));
        if (x->a[i]->t == LT_P) ly_fail();
        Def *d = xcalloc(1, sizeof *d);
        d->kind = D_BOUND, d->var_index = -1;
        Expr *b = xcalloc(1, sizeof *b);
        *b = *e->args[i];
        b->kind = K_BOUND, b->def = d, b->n = 0, b->args = NULL, b->nb = 0, b->bounds = NULL;
        b->fixed = 0, b->pure = 0, b->apure = 0, b->nanames = 0, b->anames = NULL, b->value = NULL, b->fast = NULL, b->fast_fcn = NULL;
        s->args[i] = b, x->defs[i] = d;
    }
    x->e = s, x->c = c;
    return x;
}

/* e, which reads no state, computed by the engine from its inputs. */
static Ln *ly_generic(Expr *e, Ctx c, LyEnv *env) {
    LyEnv *in = NULL;
    if (expr_scan(e) & (SCAN_IMPURE | SCAN_PRINTS)) ly_fail();   /* computed each time, as TLC does */
    if (!ly_free(e, c, env, &in, 0)) return ly_shallow(e, c, env);
    if (!in) {   /* a constant */
        EvalState es = eval_save();
        sigjmp_buf here, *was = handler;
        int silent = silent_errors;
        handler = &here, silent_errors = 1;
        if (sigsetjmp(here, 0)) { eval_restore(es); error_reset(); handler = was, silent_errors = silent; ly_fail(); }
        Value *v = eval(e, c);
        handler = was, silent_errors = silent;
        Ln *x = ln_value(v);
        eval_restore(es);
        return x;
    }
    int n = 0;
    for (LyEnv *q = in; q; q = q->next) n++;
    Ln *x = ln_new(LN_EVAL, ly_boolean_kind(e) ? LT_B : LT_ID, n);
    x->e = e, x->c = c;
    x->defs = xcalloc((size_t)n, sizeof *x->defs);
    int i = 0;
    for (LyEnv *q = in; q; q = q->next, i++) x->defs[i] = q->d, x->a[i] = q->n;
    return x;
}

static Ln *ly_val(Ln *x) {   /* a value: a place read */
    if (x->t != LT_P) return x;
    Ln *r = ln_new(LN_READ, LT_ID, 1);
    r->a[0] = x, r->l = x->l;
    return r;
}

static Ln *ly_int(Ln *x) {
    x = ly_val(x);
    if (x->t == LT_I) return x;
    if (x->t != LT_ID) ly_fail();
    Ln *r = ln_new(LN_TOINT, LT_I, 1);
    r->a[0] = x;
    return r;
}

static Ln *ly_bool(Ln *x) {
    if (x->t != LT_B) ly_fail();
    return x;
}

static Ln *ly_bound(Def *d, Ctx c, LyEnv *env) {
    for (LyEnv *p = env; p; p = p->next) if (p->d == d) return p->n;
    Env *b = env_find(c.env, d);
    if (!b) ly_fail();
    if (b->v) {
        if (b->v->kind == V_OPER || b->v->kind == V_LAMBDA || b->v->kind == V_LAZY) ly_fail();
        return ln_value(b->v);
    }
    if (b->e) return ly_lower(b->e, (Ctx){b->ctx_env, b->ctx_inst}, NULL);
    ly_fail();
}

static Ln *ly_call(Def *d, Expr **args, int n, Ctx c, LyEnv *env, Expr *e) {
    if (d->kind != D_OP || d->native || d->recursive || d->nparams != n || !d->body) return ly_generic(e, c, env);
    for (int i = 0; i < n; i++) if (d->params[i]->arity) ly_fail();
    LyEnv *inner = env;
    for (int i = 0; i < n; i++) {
        LyEnv *p = xcalloc(1, sizeof *p);
        *p = (LyEnv){d->params[i], ly_lower(args[i], c, env), inner, args[i], c, env};
        inner = p;
    }
    return ly_lower(d->body, c, inner);
}

/* The domain of a bound: a subset's place, or a constant set's ids. */
static Ln *ly_domain(Expr *set, Ctx c, LyEnv *env) {
    Ln *s = ly_lower(set, c, env);
    if (s->t == LT_P && s->l->kind == LY_SUBSET) return s;
    if (s->op != LN_CONST || s->t != LT_ID) ly_fail();
    Value *v = lid_v[s->k];
    EvalState es = eval_save();
    sigjmp_buf here, *was = handler;
    int silent = silent_errors, ok = 0;
    handler = &here, silent_errors = 1;
    if (sigsetjmp(here, 0)) eval_restore(es), error_reset();
    else if (is_set(v) && !set_is_infinite(v)) {
        int64_t n = set_size(v);   /* as many as a layout's slots: past that, the engine's */
        if (n >= 0 && n <= LY_SLOTS_MAX) v = enumerate(v), ok = 1;
    }
    handler = was, silent_errors = silent;
    if (!ok) ly_fail();
    Ln *d = ln_new(LN_CONST, LT_ID, 0);
    d->k = s->k;
    d->ndom = v->n;
    d->dom = xcalloc((size_t)v->n + 1, sizeof(int));
    for (int i = 0; i < v->n; i++) d->dom[i] = lid(v->u.set.elems[i]);
    return d;
}

/* e's bound names and each one's set, in order: their number. */
static int ly_bounds(Expr *e, Def ***defs, Expr ***sets) {
    int total = 0;
    for (int i = 0; i < e->nb; i++) {
        if (e->bounds[i].tuple || !e->bounds[i].set) ly_fail();
        total += e->bounds[i].n;
    }
    *defs = xcalloc((size_t)total + 1, sizeof **defs);
    *sets = xcalloc((size_t)total + 1, sizeof **sets);
    for (int i = 0, j = 0; i < e->nb; i++)
        for (int m = 0; m < e->bounds[i].n; m++, j++) (*defs)[j] = e->bounds[i].defs[m], (*sets)[j] = e->bounds[i].set;
    return total;
}

/* A quantifier op of e over its names to the i-th, around what body lowers
   its body to: nested, the first name innermost, as for_bindings varies it
   fastest. */
static Ln *ly_quant(int op, Expr *e, int i, Ctx c, LyEnv *env, Def **defs, Expr **sets, Ln *(*body)(Expr *, Ctx, LyEnv *)) {
    if (i < 0) return body(e->args[0], c, env);
    Ln *x = ln_new(op, LT_B, 2);
    x->a[0] = ly_domain(sets[i], c, env);
    x->slot = ly_nslots++;
    Ln *s = ln_new(LN_SLOT, LT_ID, 0);
    s->k = x->slot;
    LyEnv *p = xcalloc(1, sizeof *p);
    *p = (LyEnv){.d = defs[i], .n = s, .next = env};
    x->a[1] = ly_quant(op, e, i - 1, c, p, defs, sets, body);
    Ln *y = x->a[1];   /* \A stops at what fails a filter: only \E filters */
    if (op == LN_EXISTS || op == SN_EXISTS) {
        int and = op == LN_EXISTS ? LN_AND : SN_AND;
        if (y->op == and) ly_filter(x, y->a, y->n, op == SN_EXISTS);
        else ly_filter(x, &x->a[1], 1, op == SN_EXISTS);
    }
    return x;
}

static Ln *ly_quantifier(int op, Expr *e, Ctx c, LyEnv *env, Ln *(*body)(Expr *, Ctx, LyEnv *)) {
    Def **defs;
    Expr **sets;
    int total = ly_bounds(e, &defs, &sets);
    return ly_quant(op, e, total - 1, c, env, defs, sets, body);
}

static Ln *ly_lower_b(Expr *e, Ctx c, LyEnv *env) { return ly_bool(ly_lower(e, c, env)); }

/* Whether x reads no state and no bound name but slot's. */
static int ly_only_slot(Ln *x, int slot) {
    switch (x->op) {
    case LN_CONST: return 1;
    case LN_SLOT: return x->k == slot;
    case LN_DOT: case LN_TOINT: case LN_NOT: case LN_AND: case LN_OR: case LN_IMPLIES: case LN_EQ: case LN_NEQ:
    case LN_INT: case LN_IF: case LN_EVAL:
        for (int i = 0; i < x->n; i++) if (!ly_only_slot(x->a[i], slot)) return 0;
        return 1;
    case LN_INSET: return ly_only_slot(x->a[0], slot);
    default: return 0;
    }
}

/* q, a quantifier over a subset, its body conjuncts (n of them, each a
   Boolean, or a statement whose guard is a[0]): those first that read
   only its bound name, which it filters its elements by. */
static void ly_filter(Ln *q, Ln **conj, int n, int stmt) {
    if (q->a[0]->t != LT_P) return;
    int k = 0;
    while (k < n && (stmt ? conj[k]->op == SN_GUARD && ly_only_slot(conj[k]->a[0], q->slot) : ly_only_slot(conj[k], q->slot))) k++;
    if (!k) return;
    q->nfilt = k;
    q->filt = xcalloc((size_t)k, sizeof *q->filt);
    for (int i = 0; i < k; i++) q->filt[i] = stmt ? conj[i]->a[0] : conj[i];
    size_t words = (size_t)(q->a[0]->l->n + 63) / 64;
    q->fyes = xcalloc(words, sizeof(uint64_t)), q->fno = xcalloc(words, sizeof(uint64_t));
}

static Ln *ly_lower(Expr *e, Ctx c, LyEnv *env) {
    Ln *x, *a, *b;
    switch (e->kind) {
    case X_BOOL: return ln_const(LT_B, e->num);
    case K_BOUND: return ly_bound(e->def, c, env);
    case K_DECL:
        if (e->def->kind == D_VAR) {
            if (e->def->var_index < 0 || !layouts[e->def->var_index]) ly_fail();
            x = ln_new(LN_VAR, LT_P, 0);
            x->k = e->def->var_index, x->l = layouts[x->k];
            return x;
        }
        return ly_generic(e, c, env);
    case K_PRIME:
        if (e->args[0]->kind != K_DECL || e->args[0]->def->kind != D_VAR) ly_fail();
        x = ly_lower(e->args[0], c, env);
        x->next = 1;
        return x;
    case X_APPLY:
        if (e->n != 2) return ly_generic(e, c, env);
        a = ly_lower(e->args[0], c, env);
        if (a->t != LT_P) return ly_generic(e, c, env);
        if (a->l->kind != LY_FCN) ly_fail();
        b = ly_val(ly_lower(e->args[1], c, env));
        if (b->t != LT_ID) ly_fail();
        x = ln_new(LN_APPLY, LT_P, 2);
        x->a[0] = a, x->a[1] = b, x->l = a->l->sub[0];
        return x;
    case X_DOT:
        a = ly_lower(e->args[0], c, env);
        if (a->t == LT_P) {
            if (a->l->kind != LY_REC || !a->l->perm) ly_fail();
            int64_t off = 2;
            for (int j = 0; j < a->l->n; j++) {
                Layout *f = a->l->sub[a->l->perm[j]];
                if (a->l->names[a->l->perm[j]]->u.i == e->op) {
                    x = ln_new(LN_FIELD, LT_P, 1);
                    x->a[0] = a, x->k = off, x->l = f;
                    return x;
                }
                off += f->bits;
            }
            ly_fail();
        }
        if (a->t != LT_ID) return ly_generic(e, c, env);
        x = ln_new(LN_DOT, LT_ID, 1);
        x->a[0] = a, x->k = e->op;
        return x;
    case K_NOT:
        x = ln_new(LN_NOT, LT_B, 1);
        x->a[0] = ly_lower_b(e->args[0], c, env);
        return x;
    case K_AND: case K_OR:
        x = ln_new(e->kind == K_AND ? LN_AND : LN_OR, LT_B, e->n);
        for (int i = 0; i < e->n; i++) x->a[i] = ly_lower_b(e->args[i], c, env);
        return x;
    case K_IMPLIES:
        x = ln_new(LN_IMPLIES, LT_B, 2);
        x->a[0] = ly_lower_b(e->args[0], c, env), x->a[1] = ly_lower_b(e->args[1], c, env);
        return x;
    case K_EQ: case K_NEQ:
        x = ln_new(e->kind == K_EQ ? LN_EQ : LN_NEQ, LT_B, 2);
        x->a[0] = ly_val(ly_lower(e->args[0], c, env)), x->a[1] = ly_val(ly_lower(e->args[1], c, env));
        if (x->a[0]->t == LT_P || x->a[1]->t == LT_P) ly_fail();
        if ((x->a[0]->t == LT_I) != (x->a[1]->t == LT_I)) x->a[0] = ly_int(x->a[0]), x->a[1] = ly_int(x->a[1]);
        if ((x->a[0]->t == LT_B) != (x->a[1]->t == LT_B)) ly_fail();
        return x;
    case K_IN: case K_NOTIN: {
        a = ly_val(ly_lower(e->args[0], c, env));
        if (a->t != LT_ID) ly_fail();
        b = ly_domain(e->args[1], c, env);
        Ln *in = ln_new(b->t == LT_P ? LN_IN : LN_INSET, LT_B, 2);
        in->a[0] = a, in->a[1] = b;
        if (e->kind == K_IN) return in;
        x = ln_new(LN_NOT, LT_B, 1);
        x->a[0] = in;
        return x;
    }
    case X_EXISTS: return ly_quantifier(LN_EXISTS, e, c, env, ly_lower_b);
    case X_FORALL: return ly_quantifier(LN_FORALL, e, c, env, ly_lower_b);
    case X_IF:
        x = ln_new(LN_IF, LT_B, 3);
        x->a[0] = ly_lower_b(e->args[0], c, env);
        x->a[1] = ly_val(ly_lower(e->args[1], c, env)), x->a[2] = ly_val(ly_lower(e->args[2], c, env));
        if (x->a[1]->t != x->a[2]->t) x->a[1] = ly_int(x->a[1]), x->a[2] = ly_int(x->a[2]);
        x->t = x->a[1]->t;
        return x;
    case K_CALL: {
        Def *d = e->def->replacement ? e->def->replacement : e->def;
        if (d->kind == D_VAR || d->local == 2) ly_fail();   /* a LET's definition: in its scope */
        if (d->intop && e->n == 2 && !e->def->replacement) {
            x = ln_new(LN_INT, strchr("<l>g", d->intop) ? LT_B : LT_I, 2);
            x->intop = d->intop;
            x->a[0] = ly_int(ly_lower(e->args[0], c, env)), x->a[1] = ly_int(ly_lower(e->args[1], c, env));
            return x;
        }
        if (e->n == 0 && d->kind == D_OP && !d->native && def_level(d) == 0) return ly_generic(e, c, env);
        return ly_call(d, e->args, e->n, c, env, e);
    }
    default:
        return ly_generic(e, c, env);
    }
}

/* ---- running lowered code */

static uint64_t **ly_cur, **ly_next;   /* each variable's words: the state's, its successor's */
static char *ly_assigned;
/* ly_frame: bound slots' ids */
static int ly_capframe;

static LyIds *ly_ids_of(Layout *l) {
    LyIds *t = l->ids;
    if (!t) {
        t = l->ids = xcalloc(1, sizeof *t);
        t->rid = xmalloc(sizeof(int) * (size_t)(l->n + 1));
        for (int r = 0; r < l->n; r++) t->rid[r] = -1;
    }
    if (t->n < lid_n) {
        int n = lid_n * 2;
        t->rank = xrealloc(t->rank, sizeof(int) * (size_t)n), t->ok = xrealloc(t->ok, sizeof(int) * (size_t)n);
        for (int i = t->n; i < n; i++) t->rank[i] = -2, t->ok[i] = -2;
        t->n = n;
    }
    return t;
}

/* The id of rank r's value, as packed. */
static int ly_rid(Layout *l, int r) {
    LyIds *t = ly_ids_of(l);
    if (t->rid[r] < 0) {
        if (!l->canon || !l->canon[r].s) ly_fail();
        const char *q = l->canon[r].s;
        Arena *saved = arena;
        arena = &perm_arena;
        Value *v = decode(&q);
        arena = saved;
        t->rid[r] = lid(v);
        t = ly_ids_of(l);
    }
    return t->rid[r];
}

/* The rank of the value of id in atom l, -1 if it has none. */
static int ly_rank_id(Layout *l, int id) {
    LyIds *t = ly_ids_of(l);
    int cls = lid_cls[id];
    if (t->rank[cls] == -2) {
        int r = -1, lo = 0, hi = l->n - 1;
        EvalState es = eval_save();
        sigjmp_buf here, *was = handler;
        int silent = silent_errors;
        handler = &here, silent_errors = 1;
        if (sigsetjmp(here, 0)) { eval_restore(es); error_reset(); r = -1; }
        else while (lo <= hi) {
            int mid = (lo + hi) / 2, cmp = vcmp(lid_v[cls], l->univ->u.set.elems[mid]);
            if (!cmp) { r = mid; break; }
            if (cmp < 0) hi = mid - 1;
            else lo = mid + 1;
        }
        handler = was, silent_errors = silent;
        t->rank[cls] = r;
    }
    return t->rank[cls];
}

/* The rank of id in atom l to pack it at: -1 if it has none, or if it is
   written otherwise than the rank's value is packed. */
static int ly_rank_put(Layout *l, int id) {
    int r = ly_rank_id(l, id);
    if (r < 0) return -1;
    LyIds *t = ly_ids_of(l);
    if (t->ok[id] == -2) {
        int ok = 1;
        if (!l->canon) l->canon = xcalloc((size_t)l->n, sizeof *l->canon);
        if (!l->canon[r].s) l->canon[r] = ly_enc(lid_v[id]);
        else ok = ly_same(l->canon[r], lid_v[id]);
        t->ok[id] = ok;
    }
    return t->ok[id] ? r : -1;
}

typedef struct { uint64_t *w; int64_t at; } LyPlace;

static int ly_b(Ln *x);
static int ly_rid(Layout *l, int r);
static int64_t *ly_frame;

/* The ranks of the elements of q's subset at p, in order, from after r,
   that pass q's filter: -1 past the last. */
static int ly_next_passing(Ln *q, LyPlace p, int r) {
    int n = q->a[0]->l->n;
    Layout *e = q->a[0]->l->sub[0];
    for (int base = (r + 1) & ~63; base < n; base += 64) {
        int64_t at = p.at + 1 + base;
        int m = n - base < 64 ? n - base : 64;
        uint64_t word = ly_get(p.w, &at, m) & ~q->fno[base >> 6];
        if (r + 1 > base) word &= ~(uint64_t)0 << (r + 1 - base);
        while (word) {
            int b = __builtin_ctzll(word), rank = base + b;
            word &= word - 1;
            uint64_t bit = (uint64_t)1 << b;
            if (!(q->fyes[base >> 6] & bit)) {
                ly_frame[q->slot] = ly_rid(e, rank);
                int pass = 1;
                for (int i = 0; i < q->nfilt && pass; i++) pass = ly_b(q->filt[i]);
                q->fyes[base >> 6] |= pass ? bit : 0, q->fno[base >> 6] |= pass ? 0 : bit;
                if (!pass) continue;
            }
            return rank;
        }
    }
    return -1;
}

/* The ranks of the elements of a subset of n at p, in order: r from -1. */
static int ly_next_rank(LyPlace p, int n, int r) {
    for (int64_t q = p.at + 1 + r + 1, end = p.at + 1 + n; q < end;) {
        int64_t s = q & 63;
        uint64_t word = p.w[q >> 6] >> s;
        if (word) {
            int64_t at = q + __builtin_ctzll(word);
            return at < end ? (int)(at - p.at - 1) : -1;
        }
        q += 64 - s;
    }
    return -1;
}

static int ly_slot_of(Layout *f, int id) {   /* the slot of function f at key id */
    int cls = lid_cls[id];
    if (cls >= f->nkslot) {
        int n = lid_n * 2;
        f->kslot = xrealloc(f->kslot, sizeof(int) * (size_t)n);
        memset(f->kslot + f->nkslot, 0, sizeof(int) * (size_t)(n - f->nkslot));
        f->nkslot = n;
    }
    if (!f->kslot[cls]) {
        int slot = -1;
        for (int j = 0; j < f->n && slot < 0; j++) { int k = lid(f->univ->u.set.elems[j]); if (lid_cls[k] == cls) slot = j; }   /* lid may move lid_cls */
        if (slot < 0) ly_fail();   /* not a key: the engine's, as TLC says what */
        f->kslot[cls] = slot + 1;   /* lid may have moved f->kslot's ids: none, it holds classes */
    }
    return f->kslot[cls] - 1;
}

static int64_t ly_id(Ln *x);

static LyPlace ly_place(Ln *x) {
    LyPlace p;
    switch (x->op) {
    case LN_VAR:
        if (x->next && !ly_assigned[x->k]) ly_fail();
        return (LyPlace){x->next ? ly_next[x->k] : ly_cur[x->k], 0};
    case LN_APPLY: {
        p = ly_place(x->a[0]);
        int j = ly_slot_of(x->a[0]->l, (int)ly_id(x->a[1]));
        if (j < 0) ly_fail();
        p.at += 2 + (int64_t)j * x->l->bits;
        return p;
    }
    case LN_FIELD:
        p = ly_place(x->a[0]);
        p.at += x->k;
        return p;    case LN_TARGET:
        return (LyPlace){ly_next[x->k], 0};
    }
    ly_fail();
}

typedef struct LyMemo { size_t size, n; int64_t *keys; int64_t *vals; int width; } LyMemo;

static int64_t ly_eval_generic(Ln *x) {
    int64_t key[16];
    if (x->n > 15) ly_fail();
    for (int i = 0; i < x->n; i++) {
        if (x->a[i]->t == LT_P) ly_fail();
        key[i] = ly_id(x->a[i]);   /* an id, or a Boolean's or an integer's value */
    }
    LyMemo *m = x->memo;
    if (!m) {
        m = x->memo = xcalloc(1, sizeof *m);
        m->width = x->n;
        m->size = 64;
        m->keys = xcalloc(m->size * (size_t)(m->width + 1), sizeof(int64_t));
        m->vals = xcalloc(m->size, sizeof(int64_t));
    }
    uint64_t h = 0;
    for (int i = 0; i < x->n; i++) h = fmix(h + (uint64_t)key[i]);
    for (size_t j = h & (m->size - 1);; j = (j + 1) & (m->size - 1)) {
        int64_t *k = m->keys + j * (size_t)(m->width + 1);
        if (!k[0]) break;
        if (!memcmp(k + 1, key, sizeof(int64_t) * (size_t)x->n)) return m->vals[j];
    }
    /* computed by the engine, its inputs bound */
    Env *env = x->c.env;
    for (int i = 0; i < x->n; i++) {
        Ln *in = x->a[i];
        Value *v = in->t == LT_B ? BOOLV(key[i]) : in->t == LT_I ? mk_int(key[i]) : lid_v[key[i]];
        env = mk_binding(x->defs[i], v, env);
    }
    EvalState es = eval_save();
    sigjmp_buf here, *was = handler;
    int silent = silent_errors;
    handler = &here, silent_errors = 1;
    if (sigsetjmp(here, 0)) { eval_restore(es); error_reset(); handler = was, silent_errors = silent; ly_fail(); }
    Value *v = eval(x->e, (Ctx){env, x->c.inst});
    handler = was, silent_errors = silent;
    int64_t r;
    if (x->t == LT_B) {
        if (v->kind != V_BOOL) { eval_restore(es); ly_fail(); }
        r = v->u.i;
    } else r = lid(v);
    eval_restore(es);
    if ((m->n + 1) * 2 > m->size) {   /* grown, its entries put again */
        LyMemo g = {m->size * 2, 0, NULL, NULL, m->width};
        g.keys = xcalloc(g.size * (size_t)(g.width + 1), sizeof(int64_t)), g.vals = xcalloc(g.size, sizeof(int64_t));
        for (size_t j = 0; j < m->size; j++) {
            int64_t *k = m->keys + j * (size_t)(m->width + 1);
            if (!k[0]) continue;
            uint64_t gh = 0;
            for (int i = 0; i < m->width; i++) gh = fmix(gh + (uint64_t)k[1 + i]);
            size_t t = gh & (g.size - 1);
            while (g.keys[t * (size_t)(g.width + 1)]) t = (t + 1) & (g.size - 1);
            memcpy(g.keys + t * (size_t)(g.width + 1), k, sizeof(int64_t) * (size_t)(g.width + 1));
            g.vals[t] = m->vals[j], g.n++;
        }
        xfree(m->keys), xfree(m->vals);
        *m = g;
    }
    size_t j = h & (m->size - 1);
    while (m->keys[j * (size_t)(m->width + 1)]) j = (j + 1) & (m->size - 1);
    int64_t *k = m->keys + j * (size_t)(m->width + 1);
    k[0] = 1;
    memcpy(k + 1, key, sizeof(int64_t) * (size_t)x->n);
    m->vals[j] = r, m->n++;
    return r;
}

static int ly_b(Ln *x);

/* An id's value is a scalar of one kind: values of one such kind compare
   without TLC's errors. */
static int ly_scalar(int id) { return lid_v[id]->kind <= V_MODEL; }

static int ly_ids_equal(int a, int b) {
    if (lid_cls[a] == lid_cls[b]) return 1;
    if (ly_scalar(a) && ly_scalar(b) && lid_v[a]->kind == lid_v[b]->kind) return 0;
    if (lid_v[a]->kind == V_MODEL || lid_v[b]->kind == V_MODEL) ly_fail();   /* TLC's rules for model values: the engine's */
    ly_fail();
}

/* The id of the value packed at p, of x's layout, not an atom: by its bits,
   kept in x's table while they fit a word, else by its encoding. */
static Buf ly_read_buf;
static int64_t ly_read(Ln *x, LyPlace p) {
    Layout *l = x->l;
    int64_t at = p.at;
    if (l->bits <= 16) {
        int64_t q = at;
        uint64_t bits = ly_get(p.w, &q, l->bits);
        if (!x->tab) x->ntab = 1 << l->bits, x->tab = xcalloc((size_t)x->ntab, sizeof(int));
        if (x->tab[bits]) return x->tab[bits] - 1;
        ly_read_buf.n = 0;
        ly_emit(l, p.w, &at, &ly_read_buf);
        int id = lid_encoded(ly_read_buf.s, ly_read_buf.n);
        x->tab[bits] = id + 1;
        return id;
    }
    ly_read_buf.n = 0;
    ly_emit(l, p.w, &at, &ly_read_buf);
    return lid_encoded(ly_read_buf.s, ly_read_buf.n);
}

static int64_t ly_id(Ln *x) {
    switch (x->op) {
    case LN_CONST: return x->k;
    case LN_SLOT: return ly_frame[x->k];
    case LN_READ: {
        LyPlace p = ly_place(x->a[0]);
        if (x->l->kind == LY_ATOM) return ly_rid(x->l, (int)ly_get(p.w, &p.at, x->l->bits));
        return ly_read(x, p);
    }
    case LN_DOT: {
        int id = (int)ly_id(x->a[0]);
        if (x->ntab <= id) {
            int n = lid_n * 2;
            x->tab = xrealloc(x->tab, sizeof(int) * (size_t)n);
            memset(x->tab + x->ntab, 0, sizeof(int) * (size_t)(n - x->ntab));
            x->ntab = n;
        }
        if (!x->tab[id]) {
            Value *r = lid_v[id];
            int found = -1;
            if (r->kind == V_FCN && r->made == MADE_RECORD)
                for (int i = 0; i < r->n; i++) if (r->u.fcn.keys[i]->kind == V_STR && r->u.fcn.keys[i]->u.i == x->k) found = lid(r->u.fcn.vals[i]);
            if (found < 0) ly_fail();
            if (x->ntab <= id) ly_fail();
            x->tab[id] = found + 1;
        }
        return x->tab[id] - 1;
    }
    case LN_TOINT: {
        int64_t id = ly_id(x->a[0]);   /* first: it may intern, moving lid_v */
        Value *v = lid_v[id];
        if (v->kind != V_INT) ly_fail();
        return v->u.i;
    }
    case LN_INT: {
        int64_t a = ly_id(x->a[0]), b = ly_id(x->a[1]), v = 0;
        switch (x->intop) {
        case '<': return a < b;
        case 'l': return a <= b;
        case '>': return a > b;
        case 'g': return a >= b;
        case '+': if (__builtin_add_overflow(a, b, &v) || !int_fits(v)) ly_fail(); return v;
        case '-': if (__builtin_sub_overflow(a, b, &v) || !int_fits(v)) ly_fail(); return v;
        case '*': if (__builtin_mul_overflow(a, b, &v) || !int_fits(v)) ly_fail(); return v;
        }
        ly_fail();
    }
    case LN_IF: return ly_b(x->a[0]) ? ly_id(x->a[1]) : ly_id(x->a[2]);
    case LN_EVAL: return ly_eval_generic(x);
    default: return ly_b(x);
    }
}

static int ly_b(Ln *x) {
    switch (x->op) {
    case LN_CONST: return (int)x->k;
    case LN_NOT: return !ly_b(x->a[0]);
    case LN_AND: for (int i = 0; i < x->n; i++) if (!ly_b(x->a[i])) return 0; return 1;
    case LN_OR: for (int i = 0; i < x->n; i++) if (ly_b(x->a[i])) return 1; return 0;
    case LN_IMPLIES: return !ly_b(x->a[0]) || ly_b(x->a[1]);
    case LN_EQ: case LN_NEQ: {
        int64_t a = ly_id(x->a[0]), b = ly_id(x->a[1]);
        int eq = x->a[0]->t == LT_ID ? ly_ids_equal((int)a, (int)b) : a == b;
        return x->op == LN_EQ ? eq : !eq;
    }
    case LN_IN: {
        int id = (int)ly_id(x->a[0]);
        Layout *s = x->a[1]->l;
        int r = ly_rank_id(s->sub[0], id);
        if (r < 0) ly_fail();   /* not of the universe: the engine says what it is */
        LyPlace p = ly_place(x->a[1]);
        p.at += 1 + r;
        return (int)(p.w[p.at >> 6] >> (p.at & 63) & 1);
    }
    case LN_INSET: {
        int64_t id = ly_id(x->a[0]);
        int cls = lid_cls[id];
        Ln *d = x->a[1];
        for (int i = 0; i < d->ndom; i++) if (lid_cls[d->dom[i]] == cls) return 1;
        /* not in it: as TLC, only if each element compares with it */
        if (!ly_scalar(cls)) ly_fail();
        for (int i = 0; i < d->ndom; i++) if (!ly_scalar(d->dom[i]) || lid_v[d->dom[i]]->kind != lid_v[cls]->kind) ly_fail();
        return 0;
    }
    case LN_EXISTS: case LN_FORALL: {
        int any = x->op == LN_EXISTS;
        Ln *d = x->a[0];
        if (d->t == LT_P) {
            LyPlace p = ly_place(d);
            Layout *e = d->l->sub[0];
            if (p.w[p.at >> 6] >> (p.at & 63) & 1) ly_fail();   /* an interval: the engine's */
            for (int r = x->nfilt ? ly_next_passing(x, p, -1) : ly_next_rank(p, d->l->n, -1); r >= 0;
                 r = x->nfilt ? ly_next_passing(x, p, r) : ly_next_rank(p, d->l->n, r)) {
                ly_frame[x->slot] = ly_rid(e, r);
                if (ly_b(x->a[1]) == any) return any;
            }
            return !any;
        }
        for (int i = 0; i < d->ndom; i++) {
            ly_frame[x->slot] = d->dom[i];
            if (ly_b(x->a[1]) == any) return any;
        }
        return !any;
    }
    case LN_IF: return ly_b(x->a[0]) ? ly_b(x->a[1]) : ly_b(x->a[2]);
    case LN_EVAL: return (int)ly_eval_generic(x);
    case LN_INT: return (int)ly_id(x);
    default: ly_fail();
    }
}

/* ---- actions */


static Ln *ly_stmt(Expr *e, Ctx c, LyEnv *env);

static Ln *ly_unchanged(Expr *e, Ctx c, Ln *list) {
    if (e->kind == X_TUPLE) {
        for (int i = 0; i < e->n; i++) list = ly_unchanged(e->args[i], c, list);
        return list;
    }
    if (e->kind == K_CALL && e->n == 0 && e->def->kind == D_OP && !e->def->native && !e->def->replacement && e->def->local != 2)
        return ly_unchanged(e->def->body, (Ctx){NULL, c.inst}, list);
    if (e->kind != K_DECL || e->def->kind != D_VAR || e->def->var_index < 0 || !layouts[e->def->var_index]) ly_fail();
    Ln *u = ln_new(SN_UNCHANGED, LT_B, 0);
    u->k = e->def->var_index;
    list->a = xrealloc(list->a, sizeof(Ln *) * (size_t)(list->n + 1));
    list->a[list->n++] = u;
    return list;
}

/* The place in the successor that path p of an EXCEPT reaches in l. */
static Ln *ly_path(Path *p, Layout *l, Ctx c, LyEnv *env, int var) {
    Ln *x = ln_new(LN_TARGET, LT_P, 0);
    x->k = var, x->l = l;
    for (int k = 0; k < p->n; k++) {
        Ln *y;
        if (p->fields[k] >= 0) {
            if (x->l->kind != LY_REC || !x->l->perm) ly_fail();
            int64_t off = 2;
            Layout *f = NULL;
            for (int j = 0; j < x->l->n && !f; j++) {
                Layout *g = x->l->sub[x->l->perm[j]];
                if (x->l->names[x->l->perm[j]]->u.i == p->fields[k]) f = g;
                else off += g->bits;
            }
            if (!f) ly_fail();
            y = ln_new(LN_FIELD, LT_P, 1);
            y->k = off, y->l = f;
        } else {
            if (x->l->kind != LY_FCN) ly_fail();
            y = ln_new(LN_APPLY, LT_P, 2);
            y->a[1] = ly_val(ly_lower(p->keys[k], c, env));
            if (y->a[1]->t != LT_ID) ly_fail();
            y->l = x->l->sub[0];
        }
        y->a[0] = x;
        x = y;
    }
    return x;
}

/* What var' = e gives var. */
static Ln *ly_rhs(Expr *e, Ctx c, LyEnv *env, int var) {
    Layout *l = layouts[var];
    if (e->kind == X_EXCEPT && e->n >= 2) {
        Ln *base = ly_lower(e->args[0], c, env);
        if (base->t != LT_P || base->l != l) ly_fail();
        Ln *x = ln_new(LN_EXCEPT, LT_P, 1 + 2 * (e->n - 1));
        x->a[0] = base, x->l = l;
        for (int i = 0; i < e->n - 1; i++) {
            x->a[1 + 2 * i] = ly_path(&e->paths[i], l, c, env, var);
            Ln *v = ly_val(ly_lower(e->args[i + 1], c, env));
            if (v->t == LT_P) ly_fail();
            x->a[2 + 2 * i] = v;
        }
        return x;
    }
    if (e->kind == K_CUP && l->kind == LY_SUBSET) {
        Ln *base = ly_lower(e->args[0], c, env);
        Expr *add = e->args[1];
        if (base->t == LT_P && base->l == l && add->kind == X_SETENUM) {
            Ln *x = ln_new(LN_WITH, LT_P, 1 + add->n);
            x->a[0] = base, x->l = l;
            for (int i = 0; i < add->n; i++) {
                x->a[1 + i] = ly_val(ly_lower(add->args[i], c, env));
                if (x->a[1 + i]->t == LT_P) ly_fail();
            }
            return x;
        }
    }
    Ln *v = ly_lower(e, c, env);
    return v->t == LT_P && v->l == l ? v : ly_val(v);   /* a place of its layout is copied */
}

/* The variable e' assigns, as assignable finds it, or -1. */
static int ly_assignee(Expr *e) {
    if (e->kind != K_PRIME || e->args[0]->kind != K_DECL || e->args[0]->def->kind != D_VAR) return -1;
    int var = e->args[0]->def->var_index;
    if (var < 0 || !layouts[var]) ly_fail();
    return var;
}

static Ln *ly_stmt(Expr *e, Ctx c, LyEnv *env) {
    Ln *x;
    switch (e->kind) {
    case X_BOOL: case K_NOT: case K_NEQ: case K_NOTIN:
        if (e->kind == K_NOT && e->args[0]->kind == K_UNCHANGED) ly_fail();
        goto guard;
    case K_AND: case K_OR:
        x = ln_new(e->kind == K_AND ? SN_AND : SN_OR, LT_B, e->n);
        for (int i = 0; i < e->n; i++) x->a[i] = ly_stmt(e->args[i], c, env);
        return x;
    case X_EXISTS:
        return ly_quantifier(SN_EXISTS, e, c, env, ly_stmt);
    case X_IF:
        x = ln_new(SN_IF, LT_B, 3);
        x->a[0] = ly_lower_b(e->args[0], c, env);
        x->a[1] = ly_stmt(e->args[1], c, env), x->a[2] = ly_stmt(e->args[2], c, env);
        return x;
    case K_IMPLIES:
        x = ln_new(SN_IMPLIES, LT_B, 2);
        x->a[0] = ly_lower_b(e->args[0], c, env);
        x->a[1] = ly_stmt(e->args[1], c, env);
        return x;
    case K_CALL: {
        Def *d = e->def->replacement ? e->def->replacement : e->def;
        if (d->kind != D_OP || d->native || d->nparams != e->n) goto guard;
        if (d->local == 2) ly_fail();
        if (e->n == 0 && def_level(d) == 0) goto guard;   /* TLC computes it as a constant */
        for (int i = 0; i < e->n; i++) if (d->params[i]->arity) ly_fail();
        LyEnv *inner = NULL;   /* its body sees only its parameters */
        for (int i = 0; i < e->n; i++) {
            LyEnv *p = xcalloc(1, sizeof *p);
            *p = (LyEnv){d->params[i], ly_lower(e->args[i], c, env), inner, e->args[i], c, env};
            inner = p;
        }
        return ly_stmt(d->body, (Ctx){NULL, c.inst}, inner);
    }
    case K_BOUND: {
        for (LyEnv *p = env; p; p = p->next)
            if (p->d == e->def) {   /* an argument bound to a value is a guard; mk_arg's thunk, generated */
                if (!p->e) goto guard;
                return ly_stmt(p->e, p->c, p->env);
            }
        Env *b = env_find(c.env, e->def);
        if (b && b->e) ly_fail();   /* an argument that may be an action */
        goto guard;
    }
    case K_EQ: {
        int var = ly_assignee(e->args[0]);
        if (var < 0) goto guard;
        x = ln_new(SN_ASSIGN, LT_B, 1);
        x->k = var;
        x->a[0] = ly_rhs(e->args[1], c, env, var);
        return x;
    }
    case K_IN: case K_SUBSETEQ:
        if (ly_assignee(e->args[0]) >= 0) ly_fail();   /* gen_member: the engine's */
        goto guard;
    case K_UNCHANGED:
        x = ln_new(SN_AND, LT_B, 0);
        return ly_unchanged(e->args[0], c, x);
    case X_APPLY: {
        Ln *f = ly_lower(e->args[0], c, env);
        if (f->t != LT_P) ly_fail();   /* a lazy function's body is part of the action */
        goto guard;
    }
    case X_FORALL: case X_CASE: case X_LET: case K_PARAMCALL: case K_INSTCALL: case K_CDOT: case X_SQACT: case X_ANGLEACT:
    case X_NUM: case X_STR:
        ly_fail();
    default:
        goto guard;
    }
guard:
    x = ln_new(SN_GUARD, LT_B, 1);
    x->a[0] = ly_lower_b(e, c, env);
    return x;
}

typedef struct LyAct {
    Ln *root;
    int nslots;
    long ran, gave_up;
    int why;   /* where it last gave up */
} LyAct;

static LyAct **ly_acts;   /* each action's, NULL if it does not lower */
static int *ly_why;       /* for each that does not, where lowering failed */
static int ly_words;      /* of a state's words: each variable's, a whole number of words */

static LyAct *ly_lower_action(Action *a) {
    if (a->c.inst) return NULL;
    sigjmp_buf here, *was = ly_fail_to;
    ly_fail_to = &here;
    LyAct *volatile r = NULL;
    ly_nslots = 0;
    ly_why = xrealloc(ly_why, sizeof(int) * (size_t)nactions * 2);
    ly_why[a - actions] = 0;
    ly_fail_kind = -1;
    if (sigsetjmp(here, 0)) ly_why[a - actions] = ly_fail_line, ly_why[nactions + (a - actions)] = ly_fail_kind;
    else {
        Ln *root = ly_stmt(a->e, a->c, NULL);
        r = xcalloc(1, sizeof *r);
        r->root = root, r->nslots = ly_nslots;
    }
    ly_fail_to = was;
    return r;
}

/* ---- generating */

static uint64_t *ly_cw, *ly_nw;   /* the state's words, its successor's */
static uint64_t *ly_out;          /* the successors found, ly_words each */
static int ly_nout, ly_capout;
static int ly_loaded = -1;        /* the state ly_cw holds, -1 none */
static uint64_t *ly_chash;        /* each variable's hash in it, once found */
static char *ly_chashed;
static uint64_t *ly_csum, *ly_cn; /* a subset variable's: its elements' hashes' sum, their number */
static char *ly_csummed;


static void ly_clear(uint64_t *w, int64_t at, int64_t n) {
    while (n > 0) {
        int64_t i = at >> 6, s = at & 63, m = n < 64 - s ? n : 64 - s;
        w[i] &= ~((m == 64 ? ~(uint64_t)0 : ((uint64_t)1 << m) - 1) << s);
        at += m, n -= m;
    }
}

static void ly_copy(uint64_t *dw, int64_t dat, const uint64_t *sw, int64_t sat, int64_t n) {
    if (!(dat & 63) && !(sat & 63) && !(n & 63)) { memcpy(dw + (dat >> 6), sw + (sat >> 6), (size_t)n / 8); return; }
    ly_clear(dw, dat, n);
    while (n > 0) {
        int64_t m = n < 64 ? n : 64;
        uint64_t v = ly_get(sw, &sat, m);
        ly_put(dw, &dat, m, v);
        n -= m;
    }
}

/* The value of id written at at in l. */
static void ly_write(Layout *l, uint64_t *w, int64_t at, int id) {
    if (l->kind == LY_ATOM) {
        int r = ly_rank_put(l, id);
        if (r < 0) ly_fail();
        ly_clear(w, at, l->bits);
        ly_put(w, &at, l->bits, (uint64_t)r);
        return;
    }
    size_t n = (size_t)(l->bits + 64) / 64;
    uint64_t tmp[64], *t = n <= 64 ? tmp : xcalloc(n, sizeof *t);
    memset(t, 0, sizeof(uint64_t) * (n <= 64 ? n : 0));
    int64_t pos = 0;
    EvalState es = eval_save();
    sigjmp_buf here, *was = handler;
    int silent = silent_errors, ok;
    handler = &here, silent_errors = 1;
    if (sigsetjmp(here, 0)) { eval_restore(es); error_reset(); ok = 0; }
    else ok = ly_pack(l, lid_v[id], t, &pos);
    handler = was, silent_errors = silent;
    if (ok) ly_copy(w, at, t, 0, l->bits);
    if (t != tmp) xfree(t);
    if (!ok) ly_fail();
}

typedef struct LyK { Ln *s; struct LyK *next; } LyK;
static void ly_gen(Ln *s, LyK *k);

static int ly_formula(Ln *s) {
    switch (s->op) {
    case SN_GUARD: return ly_b(s->a[0]);
    case SN_AND: for (int i = 0; i < s->n; i++) if (!ly_formula(s->a[i])) return 0; return 1;
    case SN_OR: for (int i = 0; i < s->n; i++) if (ly_formula(s->a[i])) return 1; return 0;
    case SN_IF: return ly_b(s->a[0]) ? ly_formula(s->a[1]) : ly_formula(s->a[2]);
    case SN_IMPLIES: return !ly_b(s->a[0]) || ly_formula(s->a[1]);
    default: ly_fail();   /* x' = e of an assigned x, and \E, as formulas: the engine's */
    }
}

static void ly_found(void) {
    for (int i = 0; i < nvars; i++) if (!ly_assigned[i]) ly_fail();   /* TLC's error: the engine's */
    if (ly_nout == ly_capout) ly_capout = ly_capout ? 2 * ly_capout : 64, ly_out = xrealloc(ly_out, sizeof(uint64_t) * (size_t)ly_capout * (size_t)ly_words);
    memcpy(ly_out + (size_t)ly_nout++ * (size_t)ly_words, ly_nw, sizeof(uint64_t) * (size_t)ly_words);
}

/* gen_cont: once every variable has a value, the rest are formulas. */
static void ly_cont(LyK *k) {
    if (!k) { ly_found(); return; }
    int all = 1;
    for (int i = 0; i < nvars && all; i++) all = ly_assigned[i];
    if (!all) { ly_gen(k->s, k->next); return; }
    for (; k; k = k->next) if (!ly_formula(k->s)) return;
    ly_found();
}

static void ly_assign(Ln *s, LyK *k) {
    int var = (int)s->k;
    if (ly_assigned[var]) ly_fail();   /* then a formula, x' = e: the engine's */
    Layout *l = layouts[var];
    uint64_t *w = ly_next[var];
    Ln *r = s->a[0];
    memset(w, 0, sizeof(uint64_t) * (size_t)((l->bits + 63) / 64));
    if (r->op == LN_EXCEPT || r->op == LN_WITH || r->t == LT_P) {
        LyPlace p = ly_place(r->op == LN_EXCEPT || r->op == LN_WITH ? r->a[0] : r);
        ly_copy(w, 0, p.w, p.at, l->bits);
        if (r->op == LN_EXCEPT)
            for (int i = 1; i < r->n; i += 2) {
                int id = (int)ly_id(r->a[i + 1]);
                LyPlace t = ly_place(r->a[i]);
                ly_write(r->a[i]->l, t.w, t.at, id);
            }
        else if (r->op == LN_WITH) {
            if (w[0] & 1) ly_fail();   /* an interval: the engine's */
            for (int i = 1; i < r->n; i++) {
                int rank = ly_rank_put(l->sub[0], (int)ly_id(r->a[i]));
                if (rank < 0) ly_fail();
                w[(1 + rank) >> 6] |= (uint64_t)1 << ((1 + rank) & 63);
            }
        }
    } else {
        int64_t v = ly_id(r);
        int id = r->t == LT_ID ? (int)v : lid(r->t == LT_B ? BOOLV(v) : mk_int(v));
        ly_write(l, w, 0, id);
    }
    ly_assigned[var] = 1;
    ly_cont(k);
    ly_assigned[var] = 0;
}

static void ly_gen(Ln *s, LyK *k) {
    switch (s->op) {
    case SN_AND: {
        if (!s->n) { ly_cont(k); return; }
        LyK ks[s->n];
        for (int i = s->n - 1; i >= 1; i--) ks[i] = (LyK){s->a[i], i + 1 < s->n ? &ks[i + 1] : k};
        ly_gen(s->a[0], s->n > 1 ? &ks[1] : k);
        return;
    }
    case SN_OR:
        for (int i = 0; i < s->n; i++) ly_gen(s->a[i], k);
        return;
    case SN_EXISTS: {
        Ln *d = s->a[0];
        if (d->t == LT_P) {
            LyPlace p = ly_place(d);
            Layout *e = d->l->sub[0];
            if (p.w[p.at >> 6] >> (p.at & 63) & 1) ly_fail();   /* an interval: the engine's */
            for (int r = s->nfilt ? ly_next_passing(s, p, -1) : ly_next_rank(p, d->l->n, -1); r >= 0;
                 r = s->nfilt ? ly_next_passing(s, p, r) : ly_next_rank(p, d->l->n, r)) {
                ly_frame[s->slot] = ly_rid(e, r);
                ly_gen(s->a[1], k);
            }
            return;
        }
        for (int i = 0; i < d->ndom; i++) {
            ly_frame[s->slot] = d->dom[i];
            ly_gen(s->a[1], k);
        }
        return;
    }
    case SN_IF: ly_gen(ly_b(s->a[0]) ? s->a[1] : s->a[2], k); return;
    case SN_IMPLIES: if (ly_b(s->a[0])) ly_gen(s->a[1], k); else ly_cont(k); return;
    case SN_GUARD: if (ly_b(s->a[0])) ly_cont(k); return;
    case SN_ASSIGN: ly_assign(s, k); return;
    case SN_UNCHANGED: {
        int var = (int)s->k;
        if (ly_assigned[var]) ly_fail();
        memcpy(ly_next[var], ly_cur[var], sizeof(uint64_t) * (size_t)((layouts[var]->bits + 63) / 64));
        ly_assigned[var] = 1;
        ly_cont(k);
        ly_assigned[var] = 0;
        return;
    }
    }
    ly_fail();
}

static int ly_lowered(int a) { return layout_lowering && ly_acts && ly_acts[a]; }

/* State idx's words: 0 if a value of it is not packed. */
static int ly_load(int idx) {
    if (ly_loaded == idx) return 1;
    if (!ly_woff) {
        ly_woff = xcalloc((size_t)nvars + 1, sizeof(int));
        for (int i = 0; i < nvars; i++) ly_woff[i + 1] = ly_woff[i] + (int)((layouts[i]->bits + 63) / 64);
        ly_words = ly_woff[nvars] + 1;
        ly_cw = xcalloc((size_t)ly_words, sizeof(uint64_t)), ly_nw = xcalloc((size_t)ly_words, sizeof(uint64_t));
        ly_cur = xcalloc((size_t)nvars, sizeof(uint64_t *)), ly_next = xcalloc((size_t)nvars, sizeof(uint64_t *));
        for (int i = 0; i < nvars; i++) ly_cur[i] = ly_cw + ly_woff[i], ly_next[i] = ly_nw + ly_woff[i];
        ly_assigned = xcalloc((size_t)nvars, 1);
        ly_chash = xcalloc((size_t)nvars, sizeof(uint64_t)), ly_chashed = xcalloc((size_t)nvars, 1);
        ly_csum = xcalloc((size_t)nvars, sizeof(uint64_t)), ly_cn = xcalloc((size_t)nvars, sizeof(uint64_t)), ly_csummed = xcalloc((size_t)nvars, 1);
    }
    ly_loaded = -1;
    memset(ly_cw, 0, sizeof(uint64_t) * (size_t)ly_words);
    memset(ly_chashed, 0, (size_t)nvars);
    memset(ly_csummed, 0, (size_t)nvars);
    const char *p = store.s + state_off(idx);
    for (int i = 0; i < nvars; i++) {
        if (*p != 'P') return 0;
        const char *q = p + 1;
        if (get_int(&q) != i) return 0;
        size_t bytes = (size_t)(layouts[i]->bits + 7) / 8;
        memcpy(ly_cur[i], q, bytes);
        p = q + bytes;
    }
    ly_loaded = idx;
    return 1;
}

/* Successor j's fingerprint, as fingerprint finds it of its values. */
static uint64_t ly_fp(int j) {
    const uint64_t *w = ly_out + (size_t)j * (size_t)ly_words;
    uint64_t h = 0, x;
    for (int i = 0; i < nvars; i++) {
        size_t n = (size_t)(layouts[i]->bits + 63) / 64;
        int64_t at = 0;
        uint64_t eh;
        const uint64_t *v = w + ly_woff[i], *c = ly_cur[i];
        if (!memcmp(v, c, n * sizeof(uint64_t))) {
            if (!ly_chashed[i]) ly_chash[i] = ly_hash(layouts[i], c, &at, &x), ly_chashed[i] = 1;
            eh = ly_chash[i];
        } else if (layouts[i]->kind == LY_SUBSET && n > 1) {   /* the state's, with elements added or removed */
            if (!ly_csummed[i]) ly_csum[i] = ly_bits_sum(layouts[i], c, NULL, 1, &ly_cn[i]), ly_csummed[i] = 1;
            uint64_t added, removed;
            uint64_t sum = ly_csum[i] + ly_bits_sum(layouts[i], v, c, 1, &added) - ly_bits_sum(layouts[i], c, v, 1, &removed);
            eh = fmix(sum ^ (0x05 | (ly_cn[i] + added - removed) << 8));
        } else eh = ly_hash(layouts[i], v, &at, &x);
        h = fmix(h + eh);
    }
    return h;
}

/* Successor j's values. */
static void ly_values(int j, Value **st) {
    const uint64_t *w = ly_out + (size_t)j * (size_t)ly_words;
    for (int i = 0; i < nvars; i++) st[i] = ly_kept_value(i, (const char *)(w + ly_woff[i]), (size_t)(layouts[i]->bits + 7) / 8);
}

/* The invariants lowered, each, if all are: a new successor that passes
   them on its words is added as its words, with no values made. */
static Ln **ly_invs;
static int ly_invs_known;   /* 0 not tried, 1 they lower, 2 not */
static int ly_inv_slots;
static Buf ly_record;

static int ly_invariants_lower(void) {
    if (ly_invs_known) return ly_invs_known == 1;
    ly_invs_known = 2;
    ly_invs = xcalloc((size_t)ninvariants + 1, sizeof *ly_invs);
    sigjmp_buf here, *was = ly_fail_to;
    ly_fail_to = &here;
    int i = 0;
    ly_nslots = 0;
    if (!sigsetjmp(here, 0))
        for (; i < ninvariants; i++) {
            if (invariants[i].possible || invariants[i].ctx.inst) ly_fail();
            ly_invs[i] = ly_lower_b(invariants[i].expr, invariants[i].ctx, NULL);
        }
    ly_fail_to = was;
    ly_inv_slots = ly_nslots;
    if (ly_capframe < ly_inv_slots) ly_capframe = ly_inv_slots, ly_frame = xrealloc(ly_frame, sizeof(int64_t) * (size_t)ly_capframe);
    if (i == ninvariants) ly_invs_known = 1;
    return ly_invs_known == 1;
}

/* Whether successor j passes every invariant, as its words say: 0 if one
   fails or cannot say, which the engine then finds out. */
static int ly_passes(int j) {
    uint64_t *w = ly_out + (size_t)j * (size_t)ly_words, **saved = ly_cur;
    uint64_t *at[nvars ? nvars : 1];
    for (int i = 0; i < nvars; i++) at[i] = w + ly_woff[i];
    sigjmp_buf here, *was = ly_fail_to;
    ly_fail_to = &here;
    int ok = 0;
    ly_cur = at;
    if (!sigsetjmp(here, 0)) {
        ok = 1;
        for (int i = 0; i < ninvariants && ok; i++) ok = ly_b(ly_invs[i]);
    }
    ly_cur = saved;
    ly_fail_to = was;
    return ok;
}

/* Successor j, new, added as its words, as next_emit adds one that passes
   its checks. */
static void ly_add(int j, uint64_t fp) {
    const uint64_t *w = ly_out + (size_t)j * (size_t)ly_words;
    ly_record.n = 0;
    for (int i = 0; i < nvars; i++) {
        put_tagged(&ly_record, 'P', i);
        buf_add(&ly_record, (const char *)(w + ly_woff[i]), (size_t)(layouts[i]->bits + 7) / 8);
    }
    int depth = expanding_depth + 1;
    add_record(store_put(ly_record.s, ly_record.n), fp, expanding, cur_action, depth);
    if (depth > max_depth) max_depth = depth;
    succ_count++, generated++, violation_fresh = 0;
}

/* MANYAN_LAYOUT=compare: each lowered action's successors, as the engine
   generates them too, compared value by value as encode writes them. */
static int layout_comparing;
static long ly_compared, ly_mismatched;
static int ly_cmp_j, ly_cmp_bad;
static int (*ly_real_emit)(void);
static Buf ly_cmp_a, ly_cmp_b;

static int ly_compare_emit(void) {
    if (ly_cmp_j >= ly_nout) ly_cmp_bad = 1;
    else {
        const uint64_t *w = ly_out + (size_t)ly_cmp_j * (size_t)ly_words;
        for (int i = 0; i < nvars && !ly_cmp_bad; i++) {
            int64_t at = 0;
            ly_cmp_a.n = ly_cmp_b.n = 0;
            ly_emit(layouts[i], w + ly_woff[i], &at, &ly_cmp_a);
            if (succ[i]) encode(&ly_cmp_b, succ[i]);
            if (!succ[i] || ly_cmp_a.n != ly_cmp_b.n || memcmp(ly_cmp_a.s, ly_cmp_b.s, ly_cmp_a.n)) {
                ly_cmp_bad = 1;
                if (ly_mismatched < 5) fprintf(stderr, "layout compare: action %d, successor %d, %s differs\n", cur_action, ly_cmp_j, S(vars[i]->name));
            }
        }
        if (!ly_cmp_bad && ly_fp(ly_cmp_j) != fingerprint(succ, cur_level + 1)) {
            ly_cmp_bad = 1;
            if (ly_mismatched < 5) fprintf(stderr, "layout compare: action %d, successor %d, fingerprint differs\n", cur_action, ly_cmp_j);
        }
    }
    ly_cmp_j++;
    return ly_real_emit();
}

/* Action a from state idx, lowered: its successors emitted, 1; 0 if the
   engine is to generate it. */
static int ly_expand(int idx, int a) {
    if (!ly_acts) {
        ly_acts = xcalloc((size_t)nactions, sizeof *ly_acts);
        for (int i = 0; i < nactions; i++) ly_acts[i] = ly_lower_action(&actions[i]);
    }
    LyAct *la = ly_acts[a];
    if (!la || !ly_load(idx)) return 0;
    if (ly_capframe < la->nslots) ly_capframe = la->nslots, ly_frame = xrealloc(ly_frame, sizeof(int64_t) * (size_t)ly_capframe);
    sigjmp_buf here, *was = ly_fail_to;
    ly_fail_to = &here;
    ly_nout = 0;
    memset(ly_assigned, 0, (size_t)nvars);
    la->ran++;
    if (sigsetjmp(here, 0)) {
        ly_fail_to = was;
        la->gave_up++, la->why = ly_fail_line;
        return 0;
    }
    ly_gen(la->root, NULL);
    ly_fail_to = was;
    if (layout_comparing) {
        ly_real_emit = gen_emit, gen_emit = ly_compare_emit;
        ly_cmp_j = 0, ly_cmp_bad = 0;
        memset(succ, 0, sizeof(Value *) * (size_t)nvars);
        gen(actions[a].e, actions[a].c, NULL);
        gen_emit = ly_real_emit;
        if (ly_cmp_j != ly_nout && !violation) {
            if (ly_mismatched < 5) fprintf(stderr, "layout compare: action %d, %d successors lowered, %d generated\n", a, ly_nout, ly_cmp_j);
            ly_cmp_bad = 1;
        }
        ly_compared++, ly_mismatched += ly_cmp_bad;
        return 1;
    }
    /* A successor found before is, to next_emit, only counted, unless an
       edge, a step or a property is to be written or checked of it. */
    int counted = seen_first() && !ntemporal_props && !dump_file && !naction_props && gen_emit == next_emit;
    int added = counted && !nconstraints && !naction_constraints && !npicked_explored && !layout_checking && ly_invariants_lower();
    Value **st = NEWN(Value *, nvars);
    for (int j = 0; j < ly_nout; j++) {
        uint64_t fp = ly_fp(j);
        if (counted && fp_find(fp) >= 0) {
            succ_count++, generated++, violation_fresh = 0;
            continue;
        }
        if (added && ly_passes(j)) {
            ly_add(j, fp);
            continue;
        }
        ly_values(j, st);
        memcpy(succ, st, sizeof(Value *) * (size_t)nvars);
        emit_fp = fp, emit_fp_known = seen_first();
        ly_emit_words = ly_out + (size_t)j * (size_t)ly_words, ly_emit_vals = st;
        int stop = gen_emit();
        emit_fp_known = 0, ly_emit_words = NULL, ly_emit_vals = NULL;
        if (stop) break;
    }
    memset(succ, 0, sizeof(Value *) * (size_t)nvars);
    return 1;
}

static void layout_lower_report(void) {
    if (!ly_acts) return;
    for (int a = 0; a < nactions; a++)
        if (ly_acts[a]) fprintf(stderr, "layout action %d: lowered, %ld ran, %ld given up (last at %d)\n", a, ly_acts[a]->ran, ly_acts[a]->gave_up, ly_acts[a]->why);
        else fprintf(stderr, "layout action %d: not lowered (at %d, kind %d)\n", a, ly_why[a], ly_why[nactions + a]);
    if (layout_comparing) fprintf(stderr, "layout compare: %ld actions compared, %ld differ\n", ly_compared, ly_mismatched);
}
