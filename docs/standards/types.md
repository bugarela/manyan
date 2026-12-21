# The Manyan Type Annotation Standard

Version 0.1, draft. What a type annotation says, where it goes, and which
modules are well typed.

Draft: the grammar (§4), the meaning (§5) and the operators' types (§6)
are written from Apalache 0.63.0's source; the rules of inference and the
tests of each rule are to follow. Rule numbers may change until 0.1 is
final.

## 1 Scope

This Standard defines the type annotations of a TLA⁺ module: the comments
`@type: T;` and `@typeAlias: name = T;`, the types T they may write, the
type each expression has, and the outcome of `-typecheck` on a module.

What a module means is the [Standard](tla2.md)'s, and what is printed is
the [Output Specification](output.md)'s. Version 0.1 is Type System 1.2 as
Apalache 0.63.0 checks it.

## 4 Types

### 4.1 Tokens

The text of a type is a sequence of tokens. Spaces, tabs, line feeds and
comments separate tokens. A comment begins with `//` and ends at the line's
end.

```
identifier  = (letter | "_") { letter | digit | "_" } ;
number      = digit { digit } ;
reserved    = "Int" | "Bool" | "Str" | "Real" | "Set" | "Seq" | "Rec" | "Variant" ;
typeVar     = lower | "a" digit { digit } ;
typeConst   = (* an identifier with no lower-case letter *) ;
aliasName   = lower { lower } { (upper | digit) { lower | digit } } ;
field       = identifier ;
tag         = identifier ;
```

A reserved word is not an identifier. The other tokens are `->` `=>` `=`
`(` `)` `{` `}` `[` `]` `<<` `>>` `(|` `|)` `<|` `|>` `|` `,` `:` `$`; the
longest one that fits is read.

### 4.2 Grammar

```
type        = operator | function | simple ;
operator    = (simple | "(" [ type { "," type } ] ")") "=>" type ;
function    = simple "->" type ;
simple      = "Int" | "Bool" | "Str" | "Real"
            | "Set" "(" type ")"
            | "Seq" "(" type ")"
            | "<<" type { "," type } ">>"
            | record | variant
            | typeVar | typeConst | "$" aliasName
            | "(" type ")" ;
record      = "{" [ field ":" type { "," field ":" type } ] [ "," typeVar ] "}"
            | "{" typeVar "}" ;
variant     = option { "|" option } [ "|" typeVar ]
            | "Variant" "(" [ typeVar ] ")" ;
option      = tag "(" type ")" ;
alias       = (aliasName | typeConst) "=" type ;
```

`->` and `=>` associate to the right, and neither binds tighter than the
other: `A -> B -> C` is `A -> (B -> C)`, `(A, B) => C -> D` is
`(A, B) => (C -> D)`, and `A -> B => C` is `A -> (B => C)`. `|` binds
tighter than both: `A(Int) | B(Int) -> Int` is a function from a variant.
`(T) => U` and `T => U` are the same type.

Two more forms name what the checker works with inside a record, a variant
or a tuple. They are accepted, and no expression has a type of the first:

```
row         = "(|" [ field ":" type { "|" field ":" type } ] [ "|" typeVar ] "|)"
            | "(|" typeVar "|)" ;
sparse      = "<|" [ number ":" type { "," number ":" type } ] "|>" ;
```

### 4.3 Well-formed types

- The fields of a record are distinct, and so are the tags of a variant.
- The order of fields, and of tags, does not matter: `{ a: Int, b: Str }`
  is `{ b: Str, a: Int }`.
- A record type `[a: Int]`, of Type System 1, is not a type.
- A type variable that ends a record or a variant stands for a *row*:
  fields, or tags, with their types, none of them one that is written.
- An operator type belongs to an operator, or to a parameter that is one.
  The grammar accepts it elsewhere, where no expression has it.

## 5 Meaning

A type denotes a set of TLA⁺ values, and `x : T` says `x \in T`. The
definitions are to be made, and what is proved about them, in Lean: see
`Manyanlib.Types`. What that module does not prove is not proved.

The set depends on an *assignment*: what each type variable and each
uninterpreted type stands for.

| Type | Values |
|---|---|
| `Bool` | `BOOLEAN` |
| `Int` | `Int` |
| `Str` | `STRING` |
| `Real` | `Real` |
| `C`, an uninterpreted type | the set the assignment gives C: any set that has each string `x_OF_C` the module writes |
| `a`, a type variable not a row | the set the assignment gives a: any set |
| `Set(T)` | `SUBSET T`, infinite sets too |
| `Seq(T)` | `Seq(T)` |
| `T -> U` | `UNION { [S -> U] : S \in SUBSET T }`: functions whose domain is a subset of T, any one |
| `<<T1, ..., Tn>>` | `T1 \X ... \X Tn`; for one component, the sequences of length 1 of an element of T1 |
| `{ f1: T1, ..., fn: Tn }` | `[f1 : T1, ..., fn : Tn]`: exactly those fields; `{}` has the function with an empty domain |
| `{ f1: T1, ..., fn: Tn, r }` | `[f1 : T1, ..., fn : Tn, g1 : U1, ..., gm : Um]`, where the assignment gives r the fields g1: U1, ..., gm: Um |
| `A1(T1) \| ... \| An(Tn)` | `UNION { [{"A1"} -> T1], ..., [{"An"} -> Tn] }` |
| `A1(T1) \| ... \| An(Tn) \| r` | the same, with `[{"B"} -> U]` for each tag B(U) the assignment gives r |
| `Variant(r)` | `[{"B"} -> U]` for each tag B(U) the assignment gives r; `Variant()` is empty |

A variant is what `Variants.tla` makes it: `Variant("A", v)` is
`[t \in {"A"} |-> v]`, a function whose domain has the tag alone, so it is
the record `[A |-> v]` too.

An operator type is not a set, as an operator is not a value. An operator
Op has the type `(T1, ..., Tn) => U` when, for all x1 in T1, ..., xn in Tn,
`Op(x1, ..., xn)` is in U; a parameter that is an operator ranges over the
operators that have its type.

An operator of a type with variables has that type under every assignment.

These sets overlap, so a value has no one type: `<<1, 2>>` is in
`Seq(Int)`, in `<<Int, Int>>` and in `Int -> Int`; `"a_OF_C"` is in `C` and
in `Str`; an integer is in `Int` and in `Real`. The checker gives an
expression one of them, and rejects `x = y` between two, which TLA⁺ gives
a meaning.

### 5.1 Soundness

If `e : T`, its free names have values in their types, and every partial
operator in e is applied where it is defined, then e's value is in T. A
primed variable is a free name: its value in the next state is in its type.

An operator is partial where §6's fourth column says so: there TLA⁺ does
not say what the value is. So is a recursive definition, where its
recursion does not end.

This is the statement `Manyanlib.Types` is to prove, for the operators it
covers. It does not hold for these, whose types promise what their
definitions do not give, wherever they are applied:

- `CHOOSE x : P`, unbounded: a value that satisfies P may be outside the
  type P gives x, as in `CHOOSE x : x \notin S`. It holds if every value
  that satisfies P is in that type.
- `TLCGet(i)` and `Any`: a value of whatever type the context asks for.
- `Infinity`: of type `Real`, and not in `Real` by its definition.
- `Gen(n)`: a value of any type the context asks for. Its definition in
  `Apalache.tla` is `{}`; `-symbolic` and Apalache give it a value of the
  type.

A string `x_OF_C` is why an uninterpreted type cannot be just any set: the
checker gives the literal `"x_OF_C"` the type C.

## 6 Types of the operators

A row `Tn  (p1, ..., pk)  e  S  U` says that the definition
`Op(p1, ..., pk) == e` has the type S, for every choice of S's variables,
and that no type more general than S is one of its types; and that e's
value is not specified, or not given by the operator's definition, where U
holds. An empty U means that there is none.

Where one expression has several rows it is *overloaded*: each use has the
type of one of them (§9).

An expression that takes any number of operands has its row for two;
another number is alike. `[x \in S, y \in T |-> e]` has the domain type
`<<a, b>>`, as has `[<<x, y>> \in S |-> e]`.

### 6.1 Literals and logic

```
T1    ()                1                            Int
T2    ()                1.5                          Real
T3    ()                "s"                          Str
T4    ()                "x_OF_C"                     C
T5    ()                TRUE                         Bool
T6    ()                BOOLEAN                      Set(Bool)
T7    ()                STRING                       Set(Str)
T8    (p)               ~p                           Bool => Bool
T9    (p, q)            p /\ q                       (Bool, Bool) => Bool
T10   (p, q)            p \/ q                       (Bool, Bool) => Bool
T11   (p, q)            p => q                       (Bool, Bool) => Bool
T12   (p, q)            p <=> q                      (Bool, Bool) => Bool
T13   (x, y)            x = y                        (a, a) => Bool
T14   (x, y)            x /= y                       (a, a) => Bool
T15   (S, P(_))         \A x \in S : P(x)            (Set(a), a => Bool) => Bool
T16   (S, P(_))         \E x \in S : P(x)            (Set(a), a => Bool) => Bool
T17   (P(_))            \A x : P(x)                  (a => Bool) => Bool
T18   (P(_))            \E x : P(x)                  (a => Bool) => Bool
T19   (S, P(_))         CHOOSE x \in S : P(x)        (Set(a), a => Bool) => a       no x in S satisfies P
T20   (P(_))            CHOOSE x : P(x)              (a => Bool) => a               no x satisfies P, or one outside a does (§5.1)
T21   (p, x, y)         IF p THEN x ELSE y           (Bool, a, a) => a
T22   (p, x, q, y)      CASE p -> x [] q -> y        (Bool, a, Bool, a) => a        neither p nor q
T23   (p, x, y)         CASE p -> x [] OTHER -> y    (Bool, a, a) => a
```

### 6.2 Sets

```
T24   ()                {}                           Set(a)
T25   (x, y)            {x, y}                       (a, a) => Set(a)
T26   (x, S)            x \in S                      (a, Set(a)) => Bool
T27   (x, S)            x \notin S                   (a, Set(a)) => Bool
T28   (S, T)            S \subseteq T                (Set(a), Set(a)) => Bool
T29   (S, T)            S \union T                   (Set(a), Set(a)) => Set(a)
T30   (S, T)            S \intersect T               (Set(a), Set(a)) => Set(a)
T31   (S, T)            S \ T                        (Set(a), Set(a)) => Set(a)
T32   (S)               SUBSET S                     Set(a) => Set(Set(a))
T33   (S)               UNION S                      Set(Set(a)) => Set(a)
T34   (S, T)            S \X T                       (Set(a), Set(b)) => Set(<<a, b>>)
T35   (S, P(_))         {x \in S : P(x)}             (Set(a), a => Bool) => Set(a)
T36   (S, F(_))         {F(x) : x \in S}             (Set(a), a => b) => Set(b)
T37   (S, T)            [S -> T]                     (Set(a), Set(b)) => Set(a -> b)
T38   (S, T)            [f : S, g : T]               (Set(a), Set(b)) => Set({ f: a, g: b })
```

### 6.3 Functions, tuples and records

```
T39   (S, F(_))         [x \in S |-> F(x)]           (Set(a), a => b) => (a -> b)
T40   (S, T, F(_, _))   [x \in S, y \in T |-> F(x, y)]  (Set(a), Set(b), (a, b) => c) => (<<a, b>> -> c)
T41   (x, y)            [f |-> x, g |-> y]           (a, b) => { f: a, g: b }
T42   ()                <<>>                         Seq(a)
T43   (x, y)            <<x, y>>                     (a, b) => <<a, b>>
T44   (x, y)            <<x, y>>                     (a, a) => Seq(a)
T45   (f, x)            f[x]                         (a -> b, a) => b               x \notin DOMAIN f
T46   (s, i)            s[i]                         (Seq(a), Int) => a             i \notin 1..Len(s)
T47   (t)               t[2]                         <<a, b>> => b
T48   (r)               r.f                          { f: a, b } => a
T49   (r)               r["f"]                       { f: a, b } => a
T50   (f)               DOMAIN f                     (a -> b) => Set(a)
T51   (s)               DOMAIN s                     Seq(a) => Set(Int)
T52   (t)               DOMAIN t                     <<a, b>> => Set(Int)
T53   (r)               DOMAIN r                     { a } => Set(Str)
T54   (f, x, y)         [f EXCEPT ![x] = y]          (a -> b, a, b) => (a -> b)
T55   (s, i, y)         [s EXCEPT ![i] = y]          (Seq(a), Int, a) => Seq(a)
T56   (t, y)            [t EXCEPT ![2] = y]          (<<a, b>>, b) => <<a, b>>
T57   (r, y)            [r EXCEPT !.f = y]           ({ f: a, b }, a) => { f: a, b }
```

### 6.4 Actions and temporal formulas

```
T58   (x)               x'                           a => a
T59   (x)               UNCHANGED x                  a => Bool
T60   (A)               ENABLED A                    Bool => Bool
T61   (A, x)            [A]_x                        (Bool, a) => Bool
T62   (A, x)            <<A>>_x                      (Bool, a) => Bool
T63   (A, B)            A \cdot B                    (Bool, Bool) => Bool
T64   (F)               []F                          Bool => Bool
T65   (F)               <>F                          Bool => Bool
T66   (F, G)            F ~> G                       (Bool, Bool) => Bool
T67   (F, G)            F -+-> G                     (Bool, Bool) => Bool
T68   (x, A)            WF_x(A)                      (a, Bool) => Bool
T69   (x, A)            SF_x(A)                      (a, Bool) => Bool
```

### 6.5 Naturals, Integers and Reals

```
T70   ()                Nat                          Set(Int)
T71   ()                Int                          Set(Int)
T72   ()                Real                         Set(Real)
T73   ()                Infinity                     Real                           always (§5.1)
T74   (i)               -i                           Int => Int
T75   (i, j)            i + j                        (Int, Int) => Int
T76   (i, j)            i - j                        (Int, Int) => Int
T77   (i, j)            i * j                        (Int, Int) => Int
T78   (i, j)            i \div j                     (Int, Int) => Int              j <= 0
T79   (i, j)            i % j                        (Int, Int) => Int              j <= 0
T80   (i, j)            i ^ j                        (Int, Int) => Int              j < 0, or i = 0 and j = 0
T81   (i, j)            i < j                        (Int, Int) => Bool
T82   (i, j)            i > j                        (Int, Int) => Bool
T83   (i, j)            i <= j                       (Int, Int) => Bool
T84   (i, j)            i >= j                       (Int, Int) => Bool
T85   (i, j)            i .. j                       (Int, Int) => Set(Int)
T86   (x, y)            x / y                        (Real, Real) => Real           y = 0
```

### 6.6 Sequences and FiniteSets

```
T87   (S)               Seq(S)                       Set(a) => Set(Seq(a))
T88   (s)               Len(s)                       Seq(a) => Int
T89   (s, t)            s \o t                       (Seq(a), Seq(a)) => Seq(a)
T90   (s, x)            Append(s, x)                 (Seq(a), a) => Seq(a)
T91   (s)               Head(s)                      Seq(a) => a                    s = <<>>
T92   (s)               Tail(s)                      Seq(a) => Seq(a)               s = <<>>
T93   (s, i, j)         SubSeq(s, i, j)              (Seq(a), Int, Int) => Seq(a)   i <= j, and i < 1 or j > Len(s)
T94   (s, P(_))         SelectSeq(s, P)              (Seq(a), a => Bool) => Seq(a)
T95   (S)               IsFiniteSet(S)               Set(a) => Bool
T96   (S)               Cardinality(S)               Set(a) => Int                  S is infinite
```

### 6.7 TLC

```
T97   (x, y)            x :> y                       (a, b) => (a -> b)
T98   (f, g)            f @@ g                       (a -> b, a -> b) => (a -> b)
T99   (x, y)            Print(x, y)                  (a, b) => b
T100  (x)               PrintT(x)                    a => Bool
T101  (p, m)            Assert(p, m)                 (Bool, Str) => Bool            p is FALSE
T102  ()                JavaTime                     Int
T103  (i)               TLCGet(i)                    b => a                         always (§5.1)
T104  (i, x)            TLCSet(i, x)                 (b, a) => Bool
T105  (S)               Permutations(S)              Set(a) => Set(a -> a)
T106  (s, L(_, _))      SortSeq(s, L)                (Seq(a), (a, a) => Bool) => (Int -> a)   L does not order s
T107  (S)               RandomElement(S)             Set(a) => a                    S = {}
T108  ()                Any                          a                              always (§5.1)
T109  (x)               ToString(x)                  a => Str
T110  (x)               TLCEval(x)                   a => a
```

### 6.8 Apalache

```
T111  (x, y)            x := y                       (a, a) => Bool
T112  (n)               Gen(n)                       Int => a                       always (§5.1)
T113  (p)               Skolem(p)                    Bool => Bool
T114  (S)               Guess(S)                     Set(a) => a                    S = {}
T115  (x)               Expand(x)                    a => a
T116  (p)               ConstCardinality(p)          Bool => Bool
T117  (n, F(_))         MkSeq(n, F)                  (Int, Int => a) => Seq(a)
T118  (S)               SetAsFun(S)                  Set(<<a, b>>) => (a -> b)
T119  (f, n, m)         FunAsSeq(f, n, m)            (Int -> a, Int, Int) => Seq(a) n > m, or 1..n is not in DOMAIN f
T120  (F(_, _), v, S)   ApaFoldSet(F, v, S)          ((a, b) => a, a, Set(b)) => a  S is infinite
T121  (F(_, _), v, s)   ApaFoldSeqLeft(F, v, s)      ((a, b) => a, a, Seq(b)) => a
T122  (F(_, _), n, x)   Repeat(F, n, x)              ((a, Int) => a, Int, a) => a
```

### 6.9 Variants and Option

The first operand of `Variant`, `VariantFilter`, `VariantGetUnsafe` and
`VariantGetOrElse` is a string literal, the tag. The type of each names
that tag.

```
T123  ()                UNIT                         UNIT
T124  (x)               Variant("A", x)              a => A(a) | b
T125  (v)               VariantTag(v)                Variant(a) => Str
T126  (S)               VariantFilter("A", S)        Set(A(a) | b) => Set(a)
T127  (v)               VariantGetUnsafe("A", v)     (A(a) | b) => a                VariantTag(v) /= "A"
T128  (v, x)            VariantGetOrElse("A", v, x)  (A(a) | b, a) => a
T129  (x)               Some(x)                      a => Some(a) | None(UNIT)
T130  ()                None                         Some(a) | None(UNIT)
T131  (o)               IsSome(o)                    (Some(a) | None(UNIT)) => Bool
T132  (o)               IsNone(o)                    (Some(a) | None(UNIT)) => Bool
T133  (o, F(_), G(_))   OptionCase(o, F, G)          (Some(a) | None(UNIT), a => b, UNIT => b) => b
T134  (F(_), o)         OptionMap(F, o)              (a => b, Some(a) | None(UNIT)) => Some(b) | None(UNIT)
T135  (F(_), o)         OptionFlatMap(F, o)          (a => Some(b) | None(UNIT), Some(a) | None(UNIT)) => Some(b) | None(UNIT)
T136  (o, x)            OptionGetOrElse(o, x)        (Some(a) | None(UNIT), a) => a
T137  (o)               OptionToSeq(o)               (Some(a) | None(UNIT)) => Seq(a)
T138  (o)               OptionToSet(o)               (Some(a) | None(UNIT)) => Set(a)
T139  (S)               OptionGuess(S)               Set(a) => Some(a) | None(UNIT)
T140  (f, o)            OptionFunApp(f, o)           (a -> b, Some(a) | None(UNIT)) => Some(b) | None(UNIT)   o is Some(x) with x \notin DOMAIN f
T141  (f, S)            OptionPartialFun(f, S)       (a -> b, Set(a)) => (a -> Some(b) | None(UNIT))
```

`Bags` and the community modules `BagsExt`, `Functions`, `FiniteSetsExt`,
`SequencesExt` and `Folds` have types too; their rows are to follow.
