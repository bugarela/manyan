# Manyan IR: design

Status: draft for review. Target: 0.35.0, or the minor release after it.

## Goal

Another tool, such as Quint, builds a model in memory through a C API and
checks it with Manyan's checker, with no TLA⁺ text and no command line.
Today Quint's Manyan backend goes Quint → Apalache (Java) → TLA⁺ text →
the `manyan` executable. With the IR it goes Quint → IR → the checker, in
process, through the npm package.

## Where it enters

The parser turns text into a tree of unresolved expressions: names as
text, operators by symbol (`X_` kinds in `manyan.c`). The resolver, the
level checker, the configuration's setup, the search and the report all
start from that tree. The IR builds the same tree. Everything after the
parser is shared:

    TLA⁺ text ─ parser ─┐
                        ├─ Module (X_ tree) ─ resolver ─ levels ─ setup_model ─ search ─ report
    IR builder ─────────┘                                   ▲
    .cfg text ─ cfg parser ─┬─ CfgItem list ────────────────┘
    IR model ───────────────┘

So a model gets the same verdicts, counts, traces and messages either
way. An IR module is a module like any other to the rest of Manyan: it
can EXTEND the standard modules (Naturals, Sequences, FiniteSets, TLC,
Apalache's and the CommunityModules), whose natives apply as they do
today.

## Shape

A builder, `ManyanIR *`, owns every node. A node is a `uint32_t` handle
into it, with 0 meaning none. Strings are copied in. There are no other
pointers, so Rust, Python and JS hold integers and one builder.

```c
#define MANYAN_IR_VERSION 1
typedef struct ManyanIR ManyanIR;
typedef uint32_t ManyanNode;

ManyanIR *manyan_ir_new(int version);   /* NULL if this library cannot read IR `version` */
void manyan_ir_free(ManyanIR *);
const char *manyan_ir_error(ManyanIR *);   /* the first misuse, or NULL */

/* Modules. Declarations and definitions go into the module last begun. */
ManyanNode manyan_ir_module(ManyanIR *, const char *name, const char *source);
void manyan_ir_extends(ManyanIR *, const char *module);
ManyanNode manyan_ir_constant(ManyanIR *, const char *name, int arity);
ManyanNode manyan_ir_variable(ManyanIR *, const char *name);
ManyanNode manyan_ir_param(ManyanIR *, const char *name, int arity);
ManyanNode manyan_ir_define(ManyanIR *, const char *name, size_t n, const ManyanNode *params, ManyanNode body);
ManyanNode manyan_ir_recursive(ManyanIR *, const char *name, int arity);   /* RECURSIVE, then manyan_ir_define */
ManyanNode manyan_ir_function_def(ManyanIR *, const char *name, ManyanNode bounds, ManyanNode body);   /* f[x \in S] == */
ManyanNode manyan_ir_instance(ManyanIR *, const char *name /* NULL: unnamed */, const char *module,
                              size_t n, const char *const *params, const ManyanNode *exprs);
ManyanNode manyan_ir_assume(ManyanIR *, ManyanNode e);

/* Expressions */
ManyanNode manyan_ir_bool(ManyanIR *, int);
ManyanNode manyan_ir_int(ManyanIR *, int64_t);
ManyanNode manyan_ir_bigint(ManyanIR *, const char *decimal);
ManyanNode manyan_ir_string(ManyanIR *, const char *, size_t);
ManyanNode manyan_ir_name(ManyanIR *, const char *name);   /* a constant, variable, parameter, bound name or definition */
ManyanNode manyan_ir_call(ManyanIR *, const char *name, size_t n, const ManyanNode *args);   /* a definition or parameter, by name */
ManyanNode manyan_ir_through(ManyanIR *, const char *instance, const char *name, size_t n, const ManyanNode *args);   /* I!Op(args) */
ManyanNode manyan_ir_op(ManyanIR *, ManyanOp op, size_t n, const ManyanNode *args);   /* the built-ins below */
ManyanNode manyan_ir_lambda(ManyanIR *, size_t n, const ManyanNode *params, ManyanNode body);
ManyanNode manyan_ir_bounds(ManyanIR *, size_t n, const ManyanNode *names, ManyanNode set /* 0: unbounded */, int tuple);
ManyanNode manyan_ir_bind(ManyanIR *, ManyanBinder b, size_t n, const ManyanNode *bounds, ManyanNode body);
ManyanNode manyan_ir_let(ManyanIR *, size_t n, const ManyanNode *defs, ManyanNode body);
ManyanNode manyan_ir_if(ManyanIR *, ManyanNode c, ManyanNode t, ManyanNode e);
ManyanNode manyan_ir_case(ManyanIR *, size_t n, const ManyanNode *guards, const ManyanNode *arms, ManyanNode other /* 0: none */);
ManyanNode manyan_ir_record(ManyanIR *, size_t n, const char *const *fields, const ManyanNode *values);
ManyanNode manyan_ir_record_set(ManyanIR *, size_t n, const char *const *fields, const ManyanNode *sets);
ManyanNode manyan_ir_field(ManyanIR *, ManyanNode r, const char *field);
ManyanNode manyan_ir_except(ManyanIR *, ManyanNode f, size_t n, const ManyanNode *paths, const ManyanNode *values);
ManyanNode manyan_ir_path(ManyanIR *, size_t n, const ManyanNode *keys /* or a field: manyan_ir_string with MANYAN_IR_FIELD */);
ManyanNode manyan_ir_at(ManyanIR *);   /* @ in an EXCEPT value */
ManyanNode manyan_ir_fairness(ManyanIR *, int strong, ManyanNode vars, ManyanNode action);   /* WF_vars(A), SF_vars(A) */
ManyanNode manyan_ir_model_value(ManyanIR *, const char *name);   /* for manyan_ir_assign */

/* Source locations, in the frontend's terms: each node made after this
   carries it, until the next call. */
void manyan_ir_locate(ManyanIR *, int line, int col, int end_line, int end_col);
```

Built-ins come in two kinds:

- `ManyanOp` enumerates TLA⁺'s own operators: the logic (`AND OR NOT
  IMPLIES EQUIV EQ NEQ`), sets (`SET_ENUM IN NOTIN CUP CAP SETMINUS
  SUBSETEQ SUBSET UNION TIMES DOMAIN`), functions (`TUPLE APPLY
  FUNCTION_SET`), actions and time (`PRIME UNCHANGED ENABLED SQ_ACTION
  ANGLE_ACTION CDOT ALWAYS EVENTUALLY LEADSTO WHILE`), and `BOOLEAN` and
  `STRING`. `ManyanBinder` covers `\A \E CHOOSE {x \in S : p} {e : x \in
  S} [x \in S |-> e] \AA \EE`.
- The operators of modules (`+`, `..`, `Append`, `Cardinality`, `@@`) are
  definitions, called by name with `manyan_ir_call` from a module the IR
  module EXTENDS, as TLA⁺ itself has them. Their natives and TLC's errors
  come with them.

Names follow TLA⁺'s scoping, and the resolver checks them. A name may not
shadow another, and a frontend that allows shadowing renames. A misused
builder call, such as a bad handle, a wrong count or a node of the wrong
sort, returns 0 and records the first such error. A check refuses a
builder that has one.

## The model

The configuration's statements, given on the builder:

```c
void manyan_ir_model(ManyanIR *, ManyanModel kind, const char *name);
/* MANYAN_MODEL_INIT, NEXT, SPECIFICATION, INVARIANT, PROPERTY, CONSTRAINT,
   ACTION_CONSTRAINT, SYMMETRY, VIEW, ALIAS, POSTCONDITION, CHECK_DEADLOCK_OFF */
void manyan_ir_assign(ManyanIR *, const char *constant, ManyanNode value);   /* CONSTANT c = v: v of literals and model values */
void manyan_ir_replace(ManyanIR *, const char *constant, const char *definition);   /* CONSTANT c <- d */
```

These become `CfgItem`s, as a `.cfg` file's statements do.

## Checking

```c
int manyan_check_ir(const ManyanIR *, const ManyanOptions *);
int manyan_explore_ir(const ManyanIR *, const ManyanOptions *);
```

These take the root module from the builder (the first module begun) and
the configuration from its model, and ignore `spec` and `config`.
`ManyanOptions` and `ManyanResult` are unchanged: a program built against
an older header passes the struct it knows, so neither grows (an ABI test,
below, holds them to their size and offsets). Every other option applies
as before: workers,
simulation, `-strict`, limits, `result`, `dump_trace` and so on. The check
copies what it needs out of the builder, so one builder can be checked
any number of times and changed between checks.

## Errors and traces in the frontend's terms

Every message that names a location names the IR module's `source` and
the location given by `manyan_ir_locate`, in the form TLC uses: `line 3,
col 5 to line 3, col 20 of module counter.qnt`. A frontend that gives its
own lines therefore gets messages about its own files.

What a frontend would otherwise parse out of text comes from accessors on
the last check, so `ManyanResult` keeps its layout:

```c
typedef struct { const char *source; int line, col, end_line, end_col; } ManyanLocation;
const char *manyan_error(void);                 /* the last check's error message, as printed, or NULL */
ManyanLocation manyan_error_at(void);           /* where it is; source NULL if nowhere */
ManyanLocation manyan_action_at(size_t step);   /* the action of the trace's step, as ManyanResult numbers them */
```

They live until the next check, as `ManyanResult`'s values do.

The trace's states are already values (`ManyanValue`), named by the IR's
variable names.

## Ownership

- The caller owns the builder and frees it with `manyan_ir_free`. Handles
  live as long as the builder does.
- Strings passed in are copied, so the caller may free them at once.
- A check owns nothing of the caller's. Results live until the next check,
  as today.
- One check runs at a time in a process, as today. The builder is not
  shared between threads while a call on it runs.

## Versioning and stability

- `MANYAN_IR_VERSION` is an integer. `manyan_ir_new(v)` refuses a version
  newer than the library's. A library reads every older version it has
  shipped.
- Within one version, constructors and enum values are only added, never
  renamed, renumbered or given a new meaning. Adding is a minor release
  of Manyan. Changing one bumps `MANYAN_IR_VERSION`, and the old version
  stays readable for at least two minor releases.
- The meaning is TLA⁺'s, as Manyan checks it. A change in TLC's answer
  that Manyan follows is a change to Manyan, not to the IR.
- Not promised: the text of messages, which follows TLC's.

## Proof that it is the same checker

A test-only option, `-ir-roundtrip`, translates every module the parser
reads, and the `.cfg`, through the public `manyan_ir_*` calls, keeping the
parser's locations. It then checks the rebuilt modules in place of the
parsed ones. `tests/spec_runner.py --ir` runs the whole spec corpus this
way and compares against the same `.out` files. A module that uses
something outside IR v1 (below) is counted apart, by reason, and must
fail with "outside the IR", never with a different answer. The run goes
into `make test`.

## ABI test

`tests/abi.c`, run by `make test`, checks `sizeof` and `offsetof` of every
field of `ManyanOptions` and `ManyanResult` against the 0.34.0 values.
manyan-sys's layout tests cover the same from Rust. Any change to either
struct then fails a test, and the only way forward is a new entry point.

## Hostile input

The builder is fed by other people's frontends, so every call checks its
handles, counts, sorts and names, and refuses an expression that contains
itself. `fuzz_ir` is a libFuzzer harness (built with clang, and run as a
plain driver over a corpus with gcc). It reads its input as a sequence of
builder calls with arguments drawn from the bytes, including bad handles,
wrong arities, NULL and overlong strings and cycles, then checks the
result with a time and memory limit. It runs under ASan and UBSan on
racknerd before each push of `ir`. The pass condition: no crash, leak or
hang, and every bad input ends in the builder's first error or a check's
ordinary error.

## Bindings

- **Rust** (`manyan` crate): an `Ir` builder with a `Node` newtype, and
  `check_ir(&Ir, &Options)`. `manyan-sys` gets the raw calls.
- **Python**: `manyan.IR` over ctypes, with methods named after the C
  calls. `manyan.check(ir=...)`.
- **JS/npm**: the wasm build exports the calls. `ir.js` wraps them in a
  class, and `check({ ir })` works in Node and the browser. The wasm build
  has the npm package's limits (javascript/README.md), and Quint gets
  these with it:
  - It is single-threaded: one worker, since WebAssembly cannot fork, so
    `-workers N` gives the same answer, no faster.
  - No `-jit`, which needs a C compiler at run time.
  - At most 4 GB of memory. `-memory` counts what the heap grows by.
  - Recursion holds about a thousand calls in a browser, against the
    native 5000 (Node gives 64 MB of stack, which holds more).
  - No `IOExec`, and `-metadir`, checkpoints and `-recover` work only
    on files in memory.

  A native Node addon over the C library would lift all of these. It is
  later work, out of scope here.
- Each gets a small example: a counter with an invariant that fails, and
  its trace.

## Quint proof of concept

On the user's fork (`~/github.com/soasme/quint`), branch `manyan-ir`,
never upstream: translate Quint's own IR (`QuintModule`, `QuintEx`) to
Manyan's through the npm package, in process. Quint's built-ins (`iadd`,
`Set`, `append`, …) map to `ManyanOp` or to standard-module calls. Then
run a few of Quint's examples both ways (the existing Apalache-to-TLA⁺
CLI path and the IR path) and compare verdicts, state counts and traces.

## Out of scope for IR v1

- Proofs and theorems, and TLAPS syntax.
- Labels and subexpression selectors (`A!2`, `lab::e`).
- Nested modules. A frontend makes separate IR modules instead.
- `-fmt`, `-lint`, `-typecheck`, `-symbolic`, and trace exploration specs.
  They read TLA⁺ text, or Apalache's type annotations in comments. A
  check of an IR model writes no TE spec.
- A JSON form of the IR. The builder is the one interface; a frontend
  that wants JSON can write its own walker over the builder in a page of
  code.

## Docs

- `docs/frontend.md`: "Writing a frontend for Manyan", walking through the
  counter example in C, with the mapping from a typical frontend's
  constructs.
- `docs/manual.md`'s Library section gains the IR, and its stability
  promise.
