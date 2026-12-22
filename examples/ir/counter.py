"""A model built in memory and checked with no TLA+ text, through
manyan.IR: x counts up from 0, and Inv says x < 3. The check finds the
counterexample, a trace of 4 states, and Inv named, at line 6."""
import manyan

ir = manyan.IR()
ir.module("Counter")
ir.extends("Naturals")
ir.add(ir.variable("x"), 0)
ir.add(ir.define("Init", [], ir.op(ir.EQ, [ir.name("x"), ir.int(0)])), 0)
x = ir.name("x")
ir.add(ir.define("Next", [], ir.op(ir.EQ, [ir.op(ir.PRIME, [x]), ir.call("+", [ir.name("x"), ir.int(1)])])), 0)
ir.locate(6, 1, 6, 12)   # where the frontend's source says Inv is
ir.add(ir.define("Inv", [], ir.call("<", [ir.name("x"), ir.int(3)])), 0)
ir.model(ir.INIT, "Init")
ir.model(ir.NEXT, "Next")
ir.model(ir.INVARIANT, "Inv")
assert ir.error is None, ir.error

run = ir.check()
print(run.status, run.result.violated, [s["x"] for s in run.result.states])
print(run.error.splitlines()[0])
