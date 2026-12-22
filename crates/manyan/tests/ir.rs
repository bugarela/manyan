use manyan::{Error, Ir, Location, Op, Options, Statement, Status, Step, Value};

/// x counts up from 0; Inv: x < 3. With `fail`, ASSUME 1 \div 0 = 0 at line 7.
fn counter(fail: bool) -> Ir {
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
    let (x, three) = (ir.name("x"), ir.int(3));
    let inv = ir.call("<", &[x, three]);
    let inv = ir.define("Inv", &[], inv);
    ir.add(inv, false);
    if fail {
        ir.locate(7, 8, 7, 14);
        let (one, zero) = (ir.int(1), ir.int(0));
        let div = ir.call("\\div", &[one, zero]);
        let zero = ir.int(0);
        let eq = ir.op(Op::Eq, &[div, zero]);
        let assume = ir.assume(None, eq);
        ir.add(assume, false);
    }
    ir.model(Statement::Init, "Init");
    ir.model(Statement::Next, "Next");
    ir.model(Statement::Invariant, "Inv");
    ir
}

#[test]
fn checks_as_text() {
    let ir = counter(false);
    assert_eq!(ir.error(), None);
    let outcome = ir.check(&Options::default()).unwrap();
    assert_eq!(outcome.status, Status::Safety);
    assert_eq!(outcome.violated, ["Inv"]);
    let xs: Vec<_> = outcome.states.iter().map(|s| s.field("x").cloned()).collect();
    assert_eq!(xs, (0..4).map(|i| Some(Value::Int(i))).collect::<Vec<_>>());
    assert!(outcome.error.unwrap().starts_with("Invariant Inv is violated."));
    assert_eq!(ir.check(&Options::default()).unwrap().states.len(), 4); // again
}

#[test]
fn errors_where_located() {
    let outcome = counter(true).check(&Options::default()).unwrap();
    assert_eq!(outcome.status, Status::Assumption);
    let at = Location { module: "Counter".into(), line: 7, col: 8, end_line: 7, end_col: 14 };
    assert_eq!(outcome.at, Some(at));
    assert!(outcome.error.unwrap().contains("The second argument of \\div is 0."));
}

#[test]
fn records_strings_except() {
    let mut ir = Ir::new(); // r = [a |-> "s"]; r' = [r EXCEPT !.a = "té"]; Inv: r.a = "s"
    ir.module("R");
    let r = ir.variable("r");
    ir.add(r, false);
    let (r, s) = (ir.name("r"), ir.string("s"));
    let rec = ir.record(&["a"], &[s]);
    let init = ir.op(Op::Eq, &[r, rec]);
    let init = ir.define("Init", &[], init);
    ir.add(init, false);
    let (r, r2) = (ir.name("r"), ir.name("r"));
    let (path, te) = (ir.path(&[Step::Field("a")]), ir.string("té"));
    let except = ir.except(r2, &[path], &[te]);
    let primed = ir.op(Op::Prime, &[r]);
    let next = ir.op(Op::Eq, &[primed, except]);
    let next = ir.define("Next", &[], next);
    ir.add(next, false);
    let r = ir.name("r");
    let (a, s) = (ir.field(r, "a"), ir.string("s"));
    let inv = ir.op(Op::Eq, &[a, s]);
    let inv = ir.define("Inv", &[], inv);
    ir.add(inv, false);
    ir.model(Statement::Init, "Init");
    ir.model(Statement::Next, "Next");
    ir.model(Statement::Invariant, "Inv");
    let states = ir.check(&Options::default()).unwrap().states;
    let a: Vec<_> = states.iter().map(|s| s.field("r").and_then(|r| r.field("a")).cloned()).collect();
    assert_eq!(a, [Some(Value::Str("s".into())), Some(Value::Str("té".into()))]);
}

#[test]
fn more() {
    let mut ir = Ir::new(); // tests/ir.c's more: a nested module, a label, a selector, \h2A, an AXIOM, a row
    ir.module("V");
    ir.extends("Naturals");
    ir.nested("Inner");
    ir.extends("Naturals");
    let k = ir.constant("K", 0);
    ir.add(k, false);
    let (two, k) = (ir.int(2), ir.name("K"));
    let times = ir.call("*", &[two, k]);
    let lab = ir.label("lab", &[], times);
    let twice = ir.define("Twice", &[], lab);
    ir.add(twice, false);
    ir.end();
    let n = ir.int(21);
    let i = ir.instance(Some("I"), &[], "Inner", &["K"], &[n]);
    ir.add(i, false);
    let d = ir.constant("D", 1);
    ir.add(d, false);
    let no = ir.bool(false);
    let axiom = ir.axiom(None, no);
    ir.add(axiom, false);
    let (a, g) = (ir.bool(true), ir.bool(true));
    let goal = ir.assume_prove(&[a], g);
    let theorem = ir.theorem(None, goal);
    ir.add(theorem, false);
    let i = ir.name("I");
    let twice = ir.through(i, "Twice", &[]);
    let lab = ir.through(twice, "lab", &[]);
    let h2a = ir.numeral("\\h2A");
    let left = ir.op(Op::Eq, &[lab, h2a]);
    let zero = ir.int(0);
    let d0 = ir.call("D", &[zero]);
    let five = ir.int(5);
    let right = ir.op(Op::Eq, &[d0, five]);
    let both = ir.op(Op::And, &[left, right]);
    let assume = ir.assume(None, both);
    ir.add(assume, false);
    let (zero, five) = (ir.int(0), ir.int(5));
    ir.assign_in(None, "D", &[zero], five);
    let outcome = ir.check(&Options::default()).unwrap();
    assert_eq!((outcome.status, outcome.error), (Status::Ok, None));
}

#[test]
fn misuse() {
    let mut ir = Ir::new();
    ir.module("M");
    let one = ir.int(1);
    assert_eq!(ir.op(Op::Eq, &[one, one]), manyan::Node::NONE);
    let first = ir.error().unwrap();
    assert!(first.contains("a part already"), "{first}");
    let outcome = ir.check(&Options::default()).unwrap();
    assert_eq!((outcome.status, outcome.error), (Status::Error(255), Some(first)));
    let mut ir = Ir::new();
    ir.module("a\0b");
    assert!(matches!(ir.check(&Options::default()), Err(Error::Nul)));
}
