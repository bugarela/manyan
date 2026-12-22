// A model built in memory and checked with no TLA+ text, through the npm
// package's IR: x counts up from 0, and Inv says x < 3. The check finds
// the counterexample, a trace of 4 states, and Inv named, as
// examples/ir/counter.py does in Python.
import { IR } from "@soasme/manyan";

const ir = new IR();
ir.module("Counter");
ir.extends("Naturals");
ir.add(ir.variable("x"), 0);
ir.add(ir.define("Init", [], ir.op(ir.EQ, [ir.name("x"), ir.int(0)])), 0);
const x = ir.name("x");
ir.add(ir.define("Next", [], ir.op(ir.EQ, [ir.op(ir.PRIME, [x]), ir.call("+", [ir.name("x"), ir.int(1)])])), 0);
ir.locate(6, 1, 6, 12);   // where the frontend's source says Inv is
ir.add(ir.define("Inv", [], ir.call("<", [ir.name("x"), ir.int(3)])), 0);
ir.model(ir.INIT, "Init");
ir.model(ir.NEXT, "Next");
ir.model(ir.INVARIANT, "Inv");

const { status, result, error } = await ir.check();
console.log(status, result.violated, result.states.map((s) => s.x));
console.log(error.split("\n")[0]);
