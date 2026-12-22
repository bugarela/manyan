//! A model built in memory, as a frontend builds it with manyan.h's IR, in
//! place of a module's text and its configuration (docs/frontend.md).
//!
//! ```no_run
//! use manyan::{Ir, Op, Statement};
//! let mut ir = Ir::new();
//! ir.module("Counter");
//! ir.extends("Naturals");
//! let x = ir.variable("x");
//! ir.add(x, false);
//! let (x, zero) = (ir.name("x"), ir.int(0));
//! let init = ir.op(Op::Eq, &[x, zero]);
//! let init = ir.define("Init", &[], init);
//! ir.add(init, false);
//! ir.model(Statement::Init, "Init");
//! let outcome = ir.check(&manyan::Options::default()).unwrap();
//! ```

use std::ffi::{CStr, CString, c_char, c_int};
use std::ptr;

use manyan_sys as sys;

/// A node the builder made; `Node::NONE` for none, as a misuse makes.
#[repr(transparent)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct Node(pub u32);

impl Node {
    pub const NONE: Node = Node(0);
}

/// TLA⁺'s own operators: manyan.h's `ManyanOp`, with the parts each takes there.
#[repr(i32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Op {
    And,
    Or,
    Not,
    Implies,
    Equiv,
    Eq,
    Neq,
    In,
    NotIn,
    Cup,
    Cap,
    SetMinus,
    SubsetEq,
    Subset,
    Union,
    Domain,
    Prime,
    Unchanged,
    Enabled,
    Always,
    Eventually,
    LeadsTo,
    Times,
    Cdot,
    While,
    Boolean,
    String,
    AndList,
    OrList,
    SetEnum,
    Tuple,
    Apply,
    FunctionSet,
    SqAction,
    AngleAction,
}

/// What binds names: manyan.h's `ManyanBinder`.
#[repr(i32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Binder {
    ForAll,
    Exists,
    Choose,
    Filter,
    Map,
    Function,
    TForAll,
    TExists,
}

/// A configuration's statements: manyan.h's `ManyanModel`.
#[repr(i32)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[non_exhaustive]
pub enum Statement {
    Init,
    Next,
    Specification,
    Invariant,
    Property,
    Constraint,
    ActionConstraint,
    Symmetry,
    View,
    Alias,
    Postcondition,
    CheckDeadlock,
    /// Manyan's own `_POSSIBLE`, `_PERIODIC` and `_RL_REWARD`.
    Possible,
    Periodic,
    RlReward,
}

/// Where in the frontend's source: lines and columns from 1.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Location {
    pub module: String,
    pub line: i32,
    pub col: i32,
    pub end_line: i32,
    pub end_col: i32,
}

/// The builder: each call of `manyan_ir_NAME` a method `NAME` giving the
/// node made, a count and its array one slice (`let_`, `if_` for Rust's
/// keywords). A misuse makes `Node::NONE`, and [`Ir::error`] says the
/// first. Slices that share a count must be of one length; a name with a
/// NUL byte makes [`Ir::check`] fail with [`crate::Error::Nul`].
pub struct Ir {
    raw: *mut sys::ManyanIR,
    pub(crate) nul: bool,
}

// The builder holds only its own memory; a check of it takes the process's lock.
unsafe impl Send for Ir {}

impl Default for Ir {
    fn default() -> Self {
        Self::new()
    }
}

impl Drop for Ir {
    fn drop(&mut self) {
        unsafe { sys::manyan_ir_free(self.raw) }
    }
}

impl Ir {
    pub fn new() -> Self {
        let raw = unsafe { sys::manyan_ir_new(sys::MANYAN_IR_VERSION) };
        assert!(!raw.is_null(), "manyan_ir_new: out of memory");
        Ir { raw, nul: false }
    }

    pub(crate) fn raw(&self) -> *const sys::ManyanIR {
        self.raw
    }

    /// The first misuse, or `None`.
    pub fn error(&self) -> Option<String> {
        let e = unsafe { sys::manyan_ir_error(self.raw) };
        (!e.is_null()).then(|| unsafe { CStr::from_ptr(e) }.to_string_lossy().into_owned())
    }

    fn c(&mut self, s: &str) -> CString {
        CString::new(s).unwrap_or_else(|_| {
            self.nul = true;
            CString::default()
        })
    }

    fn same(a: usize, b: usize) -> usize {
        assert_eq!(a, b, "slices that share a count are of one length");
        a
    }

    fn cs(&mut self, xs: &[&str]) -> (Vec<CString>, Vec<*const c_char>) {
        let owned: Vec<CString> = xs.iter().map(|s| self.c(s)).collect();
        let ptrs = owned.iter().map(|s| s.as_ptr()).collect();
        (owned, ptrs)
    }

    fn n(nodes: &[Node]) -> *const sys::ManyanNode {
        nodes.as_ptr().cast()
    }

    /// Where the nodes made next are.
    pub fn locate(&mut self, line: i32, col: i32, end_line: i32, end_col: i32) {
        unsafe { sys::manyan_ir_locate(self.raw, line, col, end_line, end_col) }
    }

    /// Where part `part` of `node` is, of its names: a field, a bound name, a target, a segment.
    pub fn locate_part(&mut self, node: Node, part: usize, line: i32, col: i32, end_line: i32, end_col: i32) {
        unsafe { sys::manyan_ir_locate_part(self.raw, node.0, part, line, col, end_line, end_col) }
    }
}

macro_rules! names {
    ($($(#[$doc:meta])* fn $f:ident($($a:ident),*) => $sys:ident;)*) => {
        impl Ir { $(
            $(#[$doc])*
            pub fn $f(&mut self, $($a: &str),*) -> Node {
                $(let $a = self.c($a);)*
                Node(unsafe { sys::$sys(self.raw, $($a.as_ptr()),*) })
            }
        )* }
    };
}

names! {
    /// Begin a module; the first begun is the root, which messages name.
    fn module(name) => manyan_ir_module;
    /// Begin a module nested in the module begun last, after what it holds; [`Ir::end`] ends it.
    fn nested(name) => manyan_ir_nested;
    fn extends(module) => manyan_ir_extends;
    fn variable(name) => manyan_ir_variable;
    /// As TLA+ writes it: `42`, `\h2A`, `4.2`.
    fn numeral(numeral) => manyan_ir_numeral;
    /// A name in scope, or an operator passed as an argument.
    fn name(name) => manyan_ir_name;
    /// A model value, in a value of [`Ir::assign`].
    fn model_value(name) => manyan_ir_model_value;
    /// `CONSTANT c <- d`
    fn replace(constant, definition) => manyan_ir_replace;
}

impl Ir {
    /// End the nested module begun last: what is added next is the module's it is in.
    pub fn end(&mut self) -> Node {
        Node(unsafe { sys::manyan_ir_end(self.raw) })
    }

    /// A unit to the module begun last; `local` for a LOCAL definition or instance.
    pub fn add(&mut self, unit: Node, local: bool) -> Node {
        Node(unsafe { sys::manyan_ir_add(self.raw, unit.0, local as c_int) })
    }

    pub fn constant(&mut self, name: &str, arity: i32) -> Node {
        let name = self.c(name);
        Node(unsafe { sys::manyan_ir_constant(self.raw, name.as_ptr(), arity) })
    }

    pub fn param(&mut self, name: &str, arity: i32) -> Node {
        let name = self.c(name);
        Node(unsafe { sys::manyan_ir_param(self.raw, name.as_ptr(), arity) })
    }

    pub fn recursive(&mut self, name: &str, arity: i32) -> Node {
        let name = self.c(name);
        Node(unsafe { sys::manyan_ir_recursive(self.raw, name.as_ptr(), arity) })
    }

    pub fn define(&mut self, name: &str, params: &[Node], body: Node) -> Node {
        let name = self.c(name);
        Node(unsafe { sys::manyan_ir_define(self.raw, name.as_ptr(), params.len(), Self::n(params), body.0) })
    }

    /// `f[x \in S] == body`
    pub fn function_def(&mut self, name: &str, bounds: &[Node], body: Node) -> Node {
        let name = self.c(name);
        Node(unsafe { sys::manyan_ir_function_def(self.raw, name.as_ptr(), bounds.len(), Self::n(bounds), body.0) })
    }

    /// `name == INSTANCE module WITH targets <- exprs`; `name` `None` for an unnamed one.
    pub fn instance(&mut self, name: Option<&str>, params: &[Node], module: &str, targets: &[&str], exprs: &[Node]) -> Node {
        let name = name.map(|s| self.c(s));
        let module = self.c(module);
        let (_t, targets) = self.cs(targets);
        Node(unsafe {
            sys::manyan_ir_instance(
                self.raw,
                name.as_ref().map_or(ptr::null(), |s| s.as_ptr()),
                params.len(),
                Self::n(params),
                module.as_ptr(),
                Self::same(targets.len(), exprs.len()),
                targets.as_ptr(),
                Self::n(exprs),
            )
        })
    }

    pub fn assume(&mut self, name: Option<&str>, e: Node) -> Node {
        let name = name.map(|s| self.c(s));
        Node(unsafe { sys::manyan_ir_assume(self.raw, name.as_ref().map_or(ptr::null(), |s| s.as_ptr()), e.0) })
    }

    /// An assumption TLC does not evaluate.
    pub fn axiom(&mut self, name: Option<&str>, e: Node) -> Node {
        let name = name.map(|s| self.c(s));
        Node(unsafe { sys::manyan_ir_axiom(self.raw, name.as_ref().map_or(ptr::null(), |s| s.as_ptr()), e.0) })
    }

    /// `ASSUME assumptions PROVE goal`: a theorem's statement, or an assumption of one.
    pub fn assume_prove(&mut self, assumptions: &[Node], goal: Node) -> Node {
        Node(unsafe { sys::manyan_ir_assume_prove(self.raw, assumptions.len(), Self::n(assumptions), goal.0) })
    }

    /// A theorem, without its proof.
    pub fn theorem(&mut self, name: Option<&str>, e: Node) -> Node {
        let name = name.map(|s| self.c(s));
        Node(unsafe { sys::manyan_ir_theorem(self.raw, name.as_ref().map_or(ptr::null(), |s| s.as_ptr()), e.0) })
    }

    pub fn bool(&mut self, b: bool) -> Node {
        Node(unsafe { sys::manyan_ir_bool(self.raw, b as c_int) })
    }

    /// A negative one is `-.` of its numeral.
    pub fn int(&mut self, i: i64) -> Node {
        Node(unsafe { sys::manyan_ir_int(self.raw, i) })
    }

    pub fn string(&mut self, s: &str) -> Node {
        Node(unsafe { sys::manyan_ir_string(self.raw, s.as_ptr().cast(), s.len()) })
    }

    pub fn call(&mut self, name: &str, args: &[Node]) -> Node {
        let name = self.c(name);
        Node(unsafe { sys::manyan_ir_call(self.raw, name.as_ptr(), args.len(), Self::n(args)) })
    }

    /// `prefix!name(args)`: prefix a name, call or through; `name` may be a
    /// subexpression selector, `1`, `<<`, `>>`, `:`, `@`, or `()` for `!(args)`.
    pub fn through(&mut self, prefix: Node, name: &str, args: &[Node]) -> Node {
        let name = self.c(name);
        Node(unsafe { sys::manyan_ir_through(self.raw, prefix.0, name.as_ptr(), args.len(), Self::n(args)) })
    }

    pub fn op(&mut self, op: Op, args: &[Node]) -> Node {
        Node(unsafe { sys::manyan_ir_op(self.raw, op as c_int, args.len(), Self::n(args)) })
    }

    pub fn lambda(&mut self, params: &[Node], body: Node) -> Node {
        Node(unsafe { sys::manyan_ir_lambda(self.raw, params.len(), Self::n(params), body.0) })
    }

    /// `x, y \in set`, or `<<x, y>> \in set` with `tuple`; `set` `Node::NONE` unbounded.
    pub fn bounds(&mut self, names: &[&str], tuple: bool, set: Node) -> Node {
        let (_n, names) = self.cs(names);
        Node(unsafe { sys::manyan_ir_bounds(self.raw, names.len(), names.as_ptr(), tuple as c_int, set.0) })
    }

    pub fn bind(&mut self, binder: Binder, bounds: &[Node], body: Node) -> Node {
        Node(unsafe { sys::manyan_ir_bind(self.raw, binder as c_int, bounds.len(), Self::n(bounds), body.0) })
    }

    pub fn let_(&mut self, defs: &[Node], body: Node) -> Node {
        Node(unsafe { sys::manyan_ir_let(self.raw, defs.len(), Self::n(defs), body.0) })
    }

    pub fn if_(&mut self, cond: Node, then: Node, other: Node) -> Node {
        Node(unsafe { sys::manyan_ir_if(self.raw, cond.0, then.0, other.0) })
    }

    /// `other` `Node::NONE` for no OTHER.
    pub fn case(&mut self, guards: &[Node], arms: &[Node], other: Node) -> Node {
        Node(unsafe { sys::manyan_ir_case(self.raw, Self::same(guards.len(), arms.len()), Self::n(guards), Self::n(arms), other.0) })
    }

    pub fn record(&mut self, fields: &[&str], values: &[Node]) -> Node {
        let (_f, fields) = self.cs(fields);
        Node(unsafe { sys::manyan_ir_record(self.raw, Self::same(fields.len(), values.len()), fields.as_ptr(), Self::n(values)) })
    }

    pub fn record_set(&mut self, fields: &[&str], sets: &[Node]) -> Node {
        let (_f, fields) = self.cs(fields);
        Node(unsafe { sys::manyan_ir_record_set(self.raw, Self::same(fields.len(), sets.len()), fields.as_ptr(), Self::n(sets)) })
    }

    pub fn field(&mut self, record: Node, field: &str) -> Node {
        let field = self.c(field);
        Node(unsafe { sys::manyan_ir_field(self.raw, record.0, field.as_ptr()) })
    }

    /// A path of EXCEPT: each step a key, or a field.
    pub fn path(&mut self, steps: &[Step]) -> Node {
        let keys: Vec<Node> = steps.iter().map(|s| if let Step::Key(k) = s { *k } else { Node::NONE }).collect();
        let owned: Vec<Option<CString>> = steps.iter().map(|s| if let Step::Field(f) = s { Some(self.c(f)) } else { None }).collect();
        let fields: Vec<*const c_char> = owned.iter().map(|f| f.as_ref().map_or(ptr::null(), |f| f.as_ptr())).collect();
        Node(unsafe { sys::manyan_ir_path(self.raw, steps.len(), Self::n(&keys), fields.as_ptr()) })
    }

    /// `[f EXCEPT !paths[i] = values[i], ...]`
    pub fn except(&mut self, f: Node, paths: &[Node], values: &[Node]) -> Node {
        Node(unsafe { sys::manyan_ir_except(self.raw, f.0, Self::same(paths.len(), values.len()), Self::n(paths), Self::n(values)) })
    }

    /// `@`, in an EXCEPT's value.
    pub fn at(&mut self) -> Node {
        Node(unsafe { sys::manyan_ir_at(self.raw) })
    }

    /// `name(params) :: body`
    pub fn label(&mut self, name: &str, params: &[&str], body: Node) -> Node {
        let name = self.c(name);
        let (_p, params) = self.cs(params);
        Node(unsafe { sys::manyan_ir_label(self.raw, name.as_ptr(), params.len(), params.as_ptr(), body.0) })
    }

    /// `WF_vars(action)`, or `SF_vars(action)` with `strong`.
    pub fn fairness(&mut self, strong: bool, vars: Node, action: Node) -> Node {
        Node(unsafe { sys::manyan_ir_fairness(self.raw, strong as c_int, vars.0, action.0) })
    }

    /// A statement of the configuration; `Statement::CheckDeadlock`'s name "TRUE" or "FALSE".
    pub fn model(&mut self, statement: Statement, name: &str) -> Node {
        let name = self.c(name);
        Node(unsafe { sys::manyan_ir_model(self.raw, statement as c_int, name.as_ptr()) })
    }

    /// `CONSTANT c = value`: of numbers, strings, Booleans, model values and sets of them.
    pub fn assign(&mut self, constant: &str, value: Node) -> Node {
        let constant = self.c(constant);
        Node(unsafe { sys::manyan_ir_assign(self.raw, constant.as_ptr(), value.0) })
    }

    /// `CONSTANT c(args) = [module] value`; `module` `None` for none, `args` values as `value`.
    pub fn assign_in(&mut self, module: Option<&str>, constant: &str, args: &[Node], value: Node) -> Node {
        let module = module.map(|s| self.c(s));
        let constant = self.c(constant);
        let m = module.as_ref().map_or(ptr::null(), |s| s.as_ptr());
        Node(unsafe { sys::manyan_ir_assign_in(self.raw, m, constant.as_ptr(), args.len(), Self::n(args), value.0) })
    }

    /// `CONSTANT c <- [module] d`
    pub fn replace_in(&mut self, module: Option<&str>, constant: &str, definition: &str) -> Node {
        let module = module.map(|s| self.c(s));
        let (constant, definition) = (self.c(constant), self.c(definition));
        let m = module.as_ref().map_or(ptr::null(), |s| s.as_ptr());
        Node(unsafe { sys::manyan_ir_replace_in(self.raw, m, constant.as_ptr(), definition.as_ptr()) })
    }
}

/// A step of an EXCEPT's path.
#[derive(Debug, Clone, Copy)]
pub enum Step<'a> {
    Key(Node),
    Field(&'a str),
}
