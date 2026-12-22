"""A frontend in one page: Guards, a made-up language of guarded rules,
checked through manyan.IR with no TLA+ text. Its expressions are Python's,
read with ast. A model of its own source is checked, and the trace printed
in that source's lines: the rule each step takes, the state after it,
and the line that fails.
Run it with a file of Guards, or with none for the model below."""
import ast
import sys

import manyan

SOURCE = """\
var small = 0
var big = 0
rule fill: small < 3 -> small := 3
rule pour: small > 0 and big < 5 -> small := small - 1, big := big + 1
rule empty: big == 5 -> big := 0
check big != 4
"""

OPS = {ast.Add: "+", ast.Sub: "-", ast.Mult: "*", ast.FloorDiv: "\\div", ast.Mod: "%", ast.Lt: "<",
       ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=", ast.Eq: "=", ast.NotEq: "/="}


def expr(ir, e):
    """A Python expression of names, numbers, arithmetic, comparisons and
    and/or/not, as an IR node."""
    match e:
        case ast.Constant(value=bool(b)): return ir.bool(b)
        case ast.Constant(value=int(n)): return ir.int(n)
        case ast.Name(id=x): return ir.name(x)
        case ast.UnaryOp(op=ast.Not(), operand=x): return ir.op(ir.NOT, [expr(ir, x)])
        case ast.UnaryOp(op=ast.USub(), operand=x): return ir.call("-.", [expr(ir, x)])
        case ast.BoolOp(op=op, values=xs): return ir.op(ir.AND_LIST if isinstance(op, ast.And) else ir.OR_LIST, [expr(ir, x) for x in xs])
        case ast.BinOp(left=a, op=op, right=b): return ir.call(OPS[type(op)], [expr(ir, a), expr(ir, b)])
        case ast.Compare(left=a, ops=[op], comparators=[b]): return ir.call(OPS[type(op)], [expr(ir, a), expr(ir, b)])
    raise SyntaxError(f"not Guards: {ast.unparse(e)}")


def build(source):
    """The IR of a Guards source: var NAME = EXPR, rule NAME: GUARD -> X := EXPR, ...,
    and check EXPR, one to a line. Each definition is located at its line."""
    ir, variables, rules, checks = manyan.IR(), [], [], []
    ir.module("Guards")
    ir.extends("Integers")
    parse = lambda text: expr(ir, ast.parse(text.strip(), mode="eval").body)
    for n, line in enumerate(source.splitlines(), 1):
        word, _, rest = line.partition(" ")
        ir.locate(n, 1, n, max(len(line), 1))
        if word == "var":
            x, _, init = rest.partition("=")
            variables.append((x.strip(), parse(init)))
            ir.add(ir.variable(x.strip()), 0)
        elif word == "rule":
            name, _, body = rest.partition(":")
            guard, _, updates = body.partition("->")
            changed = dict((x.strip(), parse(e)) for x, _, e in (u.partition(":=") for u in updates.split(",")))
            steps = [parse(guard)] + [ir.op(ir.EQ, [ir.op(ir.PRIME, [ir.name(x)]), e]) for x, e in changed.items()]
            kept = [ir.name(x) for x, _ in variables if x not in changed]
            if kept:
                steps.append(ir.op(ir.UNCHANGED, [ir.op(ir.TUPLE, kept)]))
            ir.add(ir.define(name.strip(), [], ir.op(ir.AND_LIST, steps)), 0)
            rules.append(name.strip())
        elif word == "check":
            checks.append(f"Check{n}")   # named for its line
            ir.add(ir.define(checks[-1], [], parse(rest)), 0)
        elif line.strip():
            raise SyntaxError(f"line {n}: not Guards: {line}")
    ir.locate(0, 0, 0, 0)
    ir.add(ir.define("Init", [], ir.op(ir.AND_LIST, [ir.op(ir.EQ, [ir.name(x), e]) for x, e in variables])), 0)
    ir.add(ir.define("Next", [], ir.op(ir.OR_LIST, [ir.name(r) for r in rules])), 0)
    ir.model(ir.INIT, "Init")
    ir.model(ir.NEXT, "Next")
    for c in checks:
        ir.model(ir.INVARIANT, c)
    if ir.error:
        raise SyntaxError(ir.error)
    return ir


source = open(sys.argv[1]).read() if len(sys.argv) > 1 else SOURCE
lines = source.splitlines()
run = build(source).check()
for action, state in zip(run.result.actions, run.result.states):   # the trace, each step at its rule's line
    at = action["location"]["beginLine"]
    print(f"{lines[at - 1] if at else 'start':<70} {dict(state)}")
if run.result.violated:
    print("fails: " + lines[int(run.result.violated[0][len("Check"):]) - 1])
elif run.at and run.at[1]:   # an error evaluating, at the line of its rule or check
    print(f"fails: {lines[run.at[1] - 1]}: {run.error.strip()}")
else:
    print((run.error or f"no error: {run.result.distinct} states").strip())
