//! A model built in memory and checked with no TLA⁺ text: x counts up from
//! 0, and Inv says x < 3. The check finds the counterexample, a trace of 4
//! states, and Inv named, as examples/ir/counter.py does in Python.
//! `cargo run --example ir_counter`
use manyan::{Ir, Op, Options, Statement};

fn main() {
    let mut ir = Ir::new();
    ir.module("Counter");
    ir.extends("Naturals");
    let x = ir.variable("x");
    ir.add(x, false);
    let (x, zero) = (ir.name("x"), ir.int(0));
    let init = ir.op(Op::Eq, &[x, zero]);
    let init = ir.define("Init", &[], init);
    ir.add(init, false);
    let (x, x2, one) = (ir.name("x"), ir.name("x"), ir.int(1));
    let (primed, plus) = (ir.op(Op::Prime, &[x]), ir.call("+", &[x2, one]));
    let next = ir.op(Op::Eq, &[primed, plus]);
    let next = ir.define("Next", &[], next);
    ir.add(next, false);
    ir.locate(6, 1, 6, 12); // where the frontend's source says Inv is
    let (x, three) = (ir.name("x"), ir.int(3));
    let inv = ir.call("<", &[x, three]);
    let inv = ir.define("Inv", &[], inv);
    ir.add(inv, false);
    ir.model(Statement::Init, "Init");
    ir.model(Statement::Next, "Next");
    ir.model(Statement::Invariant, "Inv");
    assert_eq!(ir.error(), None);

    let outcome = ir.check(&Options::default()).unwrap();
    println!("{:?} {:?} {} states", outcome.status, outcome.violated, outcome.states.len());
    println!("{}", outcome.error.unwrap_or_default().lines().next().unwrap_or(""));
}
