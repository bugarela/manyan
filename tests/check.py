"""Test manyan check, the entry point of the TLA+ checker standard: a job
folder for each verdict, its result.json, and each counterexample in ITF,
which must be a behavior of its spec (-validateTrace) with each value in
the shape of its kind. The manifest, tla-checker.toml, is the one beside
the executable's sources.

usage: check.py MANYAN"""
import json
import resource
import subprocess
import sys
import tempfile
import time
import tomllib
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent

COUNTER = """---- MODULE Counter ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 2 /\\ x' = x + 1
Cycle == x' = (x + 1) % 3
Spec == Init /\\ [][Cycle]_x /\\ WF_x(Cycle)
Stay == Init /\\ [][Cycle]_x
Small == x < 2
Grows == [][x' > x]_x
Five == <>(x = 5)
Six == <>(x = 6)
Starts == x = 1
AlwaysSmall == []Small
Both == Grows /\\ AlwaysSmall
Fails == x' = x + "a"
====
"""

# Each kind of value, and those TLA+ does not tell apart: a function on
# 1..n is a sequence however it is made, one on strings a record.
SHAPES = """---- MODULE Shapes ----
EXTENDS Integers, Sequences
CONSTANT P
VARIABLES int, bool, str, set, seq, tup, fcn, rec, map, strs, none, model, lazy, nested
Init == /\\ int = -7 /\\ bool = TRUE /\\ str = "a \\"b\\"" /\\ set = {2, 1} /\\ seq = <<1, 2>>
        /\\ tup = [i \\in 1..2 |-> i = 1] /\\ fcn = [i \\in {2, 3} |-> i] /\\ rec = [a |-> 1, b |-> "s"]
        /\\ map = [k \\in {"two words"} |-> 2147483647] /\\ strs = [k \\in {} |-> 1] /\\ none = <<>>
        /\\ model = P /\\ lazy = SUBSET {1} /\\ nested = {<<[a |-> {}]>>}
Next == UNCHANGED <<int, bool, str, set, seq, tup, fcn, rec, map, strs, none, model, lazy, nested>>
Never == int > 0
====
"""

INT = lambda n: {"#bigint": str(n)}
SHAPED = {
    "int": INT(-7), "bool": True, "str": 'a "b"', "set": {"#set": [INT(1), INT(2)]}, "seq": [INT(1), INT(2)],
    "tup": [True, False], "fcn": {"#map": [[INT(2), INT(2)], [INT(3), INT(3)]]}, "rec": {"a": INT(1), "b": "s"},
    "map": {"two words": INT(2147483647)}, "strs": [], "none": [], "model": {"#set": ["p1", "p2"]},
    "lazy": {"#set": [{"#set": []}, {"#set": [INT(1)]}]}, "nested": {"#set": [[{"a": {"#set": []}}]]},
}

# A model of a hundred million states: a check of it is still running when a test stops it.
BIG = """---- MODULE Big ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\\ y = 0
Next == \\/ x < 10000 /\\ x' = x + 1 /\\ UNCHANGED y
        \\/ y < 10000 /\\ y' = y + 1 /\\ UNCHANGED x
====
"""

INIT_NEXT = "INIT Init\nNEXT Next\n"
CHECKER = {"name": "manyan", "version": tomllib.loads((ROOT / "tla-checker.toml").read_text())["version"]}


def job(manyan, files, request):
    """The result of a job of those files and that request (text, or an
    object the protocol and the workers are added to), and each trace it
    names, by its path; a trace must be a behavior of the job's spec,
    but one of an ALIAS, which has other variables."""
    with tempfile.TemporaryDirectory() as d:
        for name, text in files.items():
            Path(d, name).write_text(text)
        if isinstance(request, dict):
            request = json.dumps({"protocol": "0.1", "workers": 1, **request})
        if request is not None:
            Path(d, "request.json").write_text(request)
        done = subprocess.run([manyan, "check", d], cwd=d, capture_output=True, text=True, timeout=120)
        assert done.returncode == 0, f"exit {done.returncode}: {done.stderr}"
        result = json.loads(Path(d, "result.json").read_text())
        assert result["checker"] == CHECKER, result
        traces = {}
        for v in result.get("violations", []):
            if "trace" not in v:
                continue
            trace = traces[v["trace"]] = json.loads(Path(d, v["trace"]).read_text())
            assert trace["#meta"]["format"] == "ITF"
            assert trace["#meta"]["violation"] == {k: v[k] for k in ("kind", "name") if k in v}
            module = json.loads(request)["module"]
            if "ALIAS" in files[f"{module}.cfg"]:
                continue
            Path(d, "behavior.cfg").write_text(
                "\n".join(line for line in files[f"{module}.cfg"].splitlines() if not line.startswith(("INVARIANT", "PROPERTY", "POSTCONDITION"))))
            replay = subprocess.run([manyan, "-validateTrace", v["trace"], "-config", "behavior.cfg", module], cwd=d,
                                    capture_output=True, text=True, timeout=120)
            assert f"The trace's {len(trace['states'])} states are a behavior" in replay.stdout, replay.stdout
        return result, traces, done.stdout


def states(trace, var="x"):
    return [int(s[var]["#bigint"]) for s in trace["states"]]


def counter(manyan, cfg, **request):
    return job(manyan, {"Counter.tla": COUNTER, "Counter.cfg": cfg}, {"module": "Counter", **request})


def test_ok(manyan):
    result, _, out = counter(manyan, INIT_NEXT)
    assert result == {"protocol": "0.1", "checker": CHECKER, "status": "ok", "search": "exhaustive",
                      "stats": {"distinctStates": 3, "generatedStates": 3, "exploredTransitions": 2, "depth": 3}}, result
    assert "Model checking completed. No error has been found." in out


def test_invariant(manyan):
    result, traces, _ = counter(manyan, INIT_NEXT + "INVARIANT Small\n")
    assert result["status"] == "violation"
    assert result["violations"] == [{"kind": "invariant", "name": "Small", "trace": "traces/violation1.itf.json"}], result
    trace = traces["traces/violation1.itf.json"]
    assert trace["vars"] == ["x"] and states(trace) == [0, 1, 2] and "loop" not in trace, trace
    assert trace["#meta"]["source"] == "Counter.tla"


def test_deadlock(manyan):
    result, traces, _ = counter(manyan, INIT_NEXT, checkDeadlock=True)
    assert result["violations"] == [{"kind": "deadlock", "trace": "traces/violation1.itf.json"}], result
    assert states(traces["traces/violation1.itf.json"]) == [0, 1, 2]


def test_lasso(manyan):
    result, traces, _ = counter(manyan, "SPECIFICATION Spec\nPROPERTY Five\n")
    assert result["violations"] == [{"kind": "temporal", "name": "Five", "trace": "traces/violation1.itf.json"}], result
    trace = traces["traces/violation1.itf.json"]
    assert states(trace) == [0, 1, 2] and trace["loop"] == 0, trace


def test_stuttering(manyan):
    result, traces, _ = counter(manyan, "SPECIFICATION Stay\nPROPERTY Five\n")
    trace = traces["traces/violation1.itf.json"]
    assert result["violations"][0]["kind"] == "temporal" and states(trace) == [0] and trace["loop"] == 0, trace


def test_properties(manyan):
    """One behavior is the counterexample of each property it violates."""
    result, traces, _ = counter(manyan, "SPECIFICATION Spec\nPROPERTY Five Six\n")
    assert [(v["kind"], v["name"]) for v in result["violations"]] == [("temporal", "Five"), ("temporal", "Six")], result
    assert len(traces) == 2


def test_action(manyan):
    result, traces, _ = counter(manyan, "SPECIFICATION Spec\nPROPERTY Grows\n")
    assert result["violations"] == [{"kind": "action", "name": "Grows", "trace": "traces/violation1.itf.json"}], result
    assert states(traces["traces/violation1.itf.json"]) == [0, 1, 2, 0]


def test_property_parts(manyan):
    """A part of a property that TLC checks and names for itself is
    violated under the name the configuration gives the property."""
    for name in ("AlwaysSmall", "Both"):
        result, traces, _ = counter(manyan, f"SPECIFICATION Spec\nPROPERTY {name}\n")
        assert result["violations"] == [{"kind": "invariant", "name": name, "trace": "traces/violation1.itf.json"}], result
        assert states(traces["traces/violation1.itf.json"]) == [0, 1, 2]
    result, _, _ = counter(manyan, "SPECIFICATION Spec\nINVARIANT Small\nPROPERTY AlwaysSmall\n")
    assert result["violations"][0]["name"] == "Small", result


def test_initial(manyan):
    """A state predicate as a PROPERTY, false in an initial state, is a
    predicate a state violates: no step is its counterexample."""
    result, traces, _ = counter(manyan, "SPECIFICATION Spec\nPROPERTY Starts\n")
    assert result["violations"] == [{"kind": "invariant", "name": "Starts", "trace": "traces/violation1.itf.json"}], result
    assert states(traces["traces/violation1.itf.json"]) == [0]


def test_assumption(manyan):
    spec = COUNTER.replace("====", "ASSUME 1 = 2\n====")
    result, _, _ = job(manyan, {"Counter.tla": spec, "Counter.cfg": INIT_NEXT}, {"module": "Counter"})
    assert result == {"protocol": "0.1", "checker": CHECKER, "status": "violation", "violations": [{"kind": "assumption"}]}, result


def test_named_assumption(manyan):
    spec = COUNTER.replace("====", "ASSUME Positive == 1 = 2\n====")
    result, _, _ = job(manyan, {"Counter.tla": spec, "Counter.cfg": INIT_NEXT}, {"module": "Counter"})
    assert result["violations"] == [{"kind": "assumption", "name": "Positive"}], result


def test_assumption_error(manyan):
    """An assumption that cannot be evaluated is an error, not a false one."""
    spec = COUNTER.replace("====", "ASSUME 1 \\div 0 = 2\n====")
    result, _, _ = job(manyan, {"Counter.tla": spec, "Counter.cfg": INIT_NEXT}, {"module": "Counter"})
    assert result["status"] == "error" and result["error"]["kind"] == "evaluation", result


def test_shapes(manyan):
    result, traces, _ = job(manyan, {"Shapes.tla": SHAPES, "Shapes.cfg": INIT_NEXT + "INVARIANT Never\nCONSTANT P = {p1, p2}\n"},
                            {"module": "Shapes"})
    trace = traces[result["violations"][0]["trace"]]
    state = dict(trace["states"][0])
    assert state.pop("#meta") == {"index": 0}
    assert sorted(trace["vars"]) == sorted(SHAPED) and state == SHAPED, state


def test_parse_error(manyan):
    spec = COUNTER.replace("Init == x = 0", "Init == x = ")
    result, _, _ = job(manyan, {"Counter.tla": spec, "Counter.cfg": INIT_NEXT}, {"module": "Counter"})
    assert result["status"] == "error" and result["error"]["kind"] == "parse", result
    assert result["error"]["location"] == {"module": "Counter", "line": 5, "column": 6}, result
    assert "Encountered" in result["error"]["message"]
    spec = COUNTER.replace("Init == x = 0", "Init == x = y")
    result, _, _ = job(manyan, {"Counter.tla": spec, "Counter.cfg": INIT_NEXT}, {"module": "Counter"})
    assert result["error"]["kind"] == "parse" and result["error"]["location"] == {"module": "Counter", "line": 4, "column": 13}, result
    result, _, _ = job(manyan, {"Counter.cfg": INIT_NEXT}, {"module": "Counter"})
    assert result["error"]["kind"] == "parse" and "location" not in result["error"], result


def test_postcondition(manyan):
    """A false POSTCONDITION is a violation, but not of a check that found another."""
    files = {"Counter.tla": COUNTER.replace("Naturals", "Naturals, TLC").replace("====", 'Seven == TLCGet("distinct") = 7\n====')}
    result, _, _ = job(manyan, {**files, "Counter.cfg": INIT_NEXT + "POSTCONDITION Seven\n"}, {"module": "Counter"})
    assert result["violations"] == [{"kind": "postcondition", "name": "Seven"}], result
    result, _, _ = job(manyan, {**files, "Counter.cfg": INIT_NEXT + "INVARIANT Small\nPOSTCONDITION Seven\n"}, {"module": "Counter"})
    assert [(v["kind"], v["name"]) for v in result["violations"]] == [("invariant", "Small")], result


def test_alias(manyan):
    """A trace has the ALIAS's fields, on the step to the next state and,
    from a lasso's last state, on the step back; where it fails, why."""
    for alias, last in (("[step |-> <<x, x'>>]", None), ("[step |-> 1 \\div (2 - x)]", "_ALIASEvalError")):
        spec = COUNTER.replace("====", f"Shown == {alias}\n====")
        result, traces, _ = job(manyan, {"Counter.tla": spec, "Counter.cfg": "SPECIFICATION Spec\nPROPERTY Five\nALIAS Shown\n"}, {"module": "Counter"})
        trace = traces[result["violations"][0]["trace"]]
        if last:
            assert trace["vars"] == ["step", "x", last] and last in trace["states"][-1] and last not in trace["states"][0], trace
        else:
            steps = [[int(n["#bigint"]) for n in s["step"]] for s in trace["states"]]
            assert trace["vars"] == ["step"] and steps[-1][1] == steps[trace["loop"]][0], trace
            assert all(a[1] == b[0] for a, b in zip(steps, steps[1:])), trace


def test_config_error(manyan):
    result, _, _ = counter(manyan, INIT_NEXT + "INVARIANT Missing\n")
    assert result["status"] == "error" and result["error"]["kind"] == "config", result
    assert result["error"]["message"].startswith("The invariant Missing specified in the configuration file")
    result, _, _ = job(manyan, {"Counter.tla": COUNTER}, {"module": "Counter"})
    assert result["error"] == {"kind": "config", "message": "Cannot open the configuration file Counter.cfg."}, result
    result, _, _ = job(manyan, {"Counter.tla": COUNTER, "Other.cfg": INIT_NEXT}, {"module": "Counter", "config": "Other.cfg"})
    assert result["status"] == "ok", result


def test_evaluation_error(manyan):
    result, _, _ = counter(manyan, "INIT Init\nNEXT Fails\n")
    assert result["status"] == "error" and result["error"]["kind"] == "evaluation", result
    assert "Cannot cast tlc2.value.impl.StringValue" in result["error"]["message"]
    assert "violations" not in result


def test_error_message(manyan):
    """An error's message is its first error whole, whatever strings the spec has."""
    odd = 'IF "1 states generated, 2" = 1 THEN 0 ELSE 0'
    for old, new in (("Init == x = 0", f"Init == x = {odd}"), ("x' = x + 1", f"x' = {odd}")):
        spec = COUNTER.replace(old, new)
        result, _, _ = job(manyan, {"Counter.tla": spec, "Counter.cfg": INIT_NEXT}, {"module": "Counter"})
        assert result["error"]["kind"] == "evaluation", result
        assert 'string "1 states generated, 2" with non-string' in result["error"]["message"], result


def test_initial_error_stats(manyan):
    """An error among the initial states comes after no transition."""
    spec = COUNTER.replace("====", 'Bad == x + "a" > 0\n====')
    result, _, _ = job(manyan, {"Counter.tla": spec, "Counter.cfg": INIT_NEXT + "INVARIANT Bad\n"}, {"module": "Counter"})
    assert result["status"] == "error" and result["stats"]["exploredTransitions"] == 0, result


def big(manyan, d, workers=1, **run):
    """A check of BIG, started in the job folder d."""
    Path(d, "Big.tla").write_text(BIG)
    Path(d, "Big.cfg").write_text(INIT_NEXT)
    Path(d, "request.json").write_text(json.dumps({"protocol": "0.1", "module": "Big", "workers": workers}))
    return subprocess.Popen([manyan, "check", d], cwd=d, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, **run)


def test_stopped(manyan):
    """A check that SIGTERM stops has printed what it found so far, and
    its result has no verdict but the counts so far; no worker outlives it."""
    for workers in (1, 4):
        with tempfile.TemporaryDirectory() as d:
            check = big(manyan, d, workers)
            time.sleep(2)
            check.terminate()
            out, _ = check.communicate(timeout=5)  # the pipe's end: each process of the check is gone
            result = json.loads(Path(d, "result.json").read_text())
        assert check.returncode == 0 and "Finished computing initial states" in out, (check.returncode, out)
        assert result["status"] == "unknown" and result["reason"] == "interrupted" and result["checker"] == CHECKER, result
        assert 1 < result["stats"]["distinctStates"] < 10001 ** 2, result


def test_time_limit(manyan):
    began = time.time()
    result, _, _ = job(manyan, {"Big.tla": BIG, "Big.cfg": INIT_NEXT}, {"module": "Big", "timeLimit": 1})
    assert result["status"] == "unknown" and result["reason"] == "timeout", result
    assert 1 < result["stats"]["distinctStates"] < 10001 ** 2 and time.time() - began < 5, result
    result, _, _ = counter(manyan, INIT_NEXT, timeLimit=60)
    assert result["status"] == "ok", result


def test_out_of_memory(manyan):
    """A check that runs out of memory has no verdict. macOS sets no RLIMIT_AS."""
    if sys.platform == "darwin":
        return
    with tempfile.TemporaryDirectory() as d:
        big(manyan, d, preexec_fn=lambda: resource.setrlimit(resource.RLIMIT_AS, (300 << 20, 300 << 20))).communicate(timeout=120)
        result = json.loads(Path(d, "result.json").read_text())
    assert result["status"] == "unknown" and result["reason"] == "memory", result


def test_exit(manyan):
    """A search that TLCSet("exit", TRUE) ends with states left has no verdict."""
    spec = COUNTER.replace("Naturals", "Naturals, TLC").replace("x < 2 /\\", 'x < 2 /\\ TLCSet("exit", TRUE) /\\')
    result, _, _ = job(manyan, {"Counter.tla": spec, "Counter.cfg": INIT_NEXT}, {"module": "Counter"})
    assert result["status"] == "unknown" and result["reason"] == "incomplete", result


def test_requires(manyan):
    """A capability the manifest lists is known; any other is one Manyan lacks."""
    capabilities = tomllib.loads((ROOT / "tla-checker.toml").read_text())["capabilities"]
    result, _, _ = counter(manyan, INIT_NEXT, requires=capabilities)
    assert result["status"] == "ok", result
    for requires in (["invariant", "bounded"], [1]):
        result, _, _ = counter(manyan, INIT_NEXT, requires=requires)
        assert result["status"] == "error" and result["error"]["kind"] == "unsupported", result
    assert "bounded" in counter(manyan, INIT_NEXT, requires=["bounded"])[0]["error"]["message"]


def test_options(manyan):
    """The manifest declares no option, so each is one Manyan lacks."""
    assert "options" not in tomllib.loads((ROOT / "tla-checker.toml").read_text())
    result, _, _ = counter(manyan, INIT_NEXT, options={"depth": 20})
    assert result["status"] == "error" and result["error"]["kind"] == "unsupported" and "depth" in result["error"]["message"], result
    result, _, _ = counter(manyan, INIT_NEXT, options={})
    assert result["status"] == "ok", result


def test_warnings(manyan):
    """TLC's warning of symmetry with a temporal property is the result's."""
    spec = COUNTER.replace("Naturals", "Naturals, TLC").replace("====", "CONSTANT P\nSym == Permutations(P)\n====")
    result, _, _ = job(manyan, {"Counter.tla": spec, "Counter.cfg": "SPECIFICATION Spec\nPROPERTY Five\nSYMMETRY Sym\nCONSTANT P = {p1, p2}\n"}, {"module": "Counter"})
    assert result["status"] == "violation" and len(result["warnings"]) == 1, result
    assert result["warnings"][0].startswith("Declaring symmetry during liveness checking is dangerous."), result
    assert "warnings" not in counter(manyan, "SPECIFICATION Spec\nPROPERTY Five\n")[0]


def test_protocol(manyan):
    files = {"Counter.tla": COUNTER, "Counter.cfg": INIT_NEXT}
    for request in (None, "{", "[]", '{"protocol": "0.1"}', '{"module": "Counter"}', '{"protocol": "1.0", "module": "Counter"}',
                    '{"protocol": "0.1", "module": "Counter", "workers": 0}',
                    '{"protocol": "0.1", "module": "Counter", "workers": "many"}'):
        result, _, _ = job(manyan, files, request)
        assert result["status"] == "error" and result["error"]["kind"] == "protocol" and result["error"]["message"], (request, result)
    for request in ('{"protocol": "0.7", "module": "Counter", "later": [1]}', '{"protocol": "0.1", "module": "Counter", "workers": "auto"}',
                    '{"protocol": "0.1", "module": "Counter", "workers": 3}'):
        result, _, _ = job(manyan, files, request)
        assert result["protocol"] == "0.1" and result["status"] == "ok", (request, result)


def test_manifest(manyan):
    manifest = tomllib.loads((ROOT / "tla-checker.toml").read_text())
    assert manifest["protocol"] == "0.1" and manifest["name"] == "manyan" and manifest["compatibility"] == "tlc"
    version = subprocess.run([manyan, "-version"], capture_output=True, text=True).stdout
    assert version == f"manyan version {manifest['version']}\n", version
    assert (ROOT / manifest["command"][0]).is_file()


def main():
    manyan = str(Path(sys.argv[1]).resolve())
    tests = [f for name, f in sorted(globals().items()) if name.startswith("test_")]
    failed = 0
    for test in tests:
        try:
            test(manyan)
        except Exception as e:  # an assertion, or a result that is not what a test reads
            failed += 1
            print("FAIL", test.__name__, repr(e)[:2000])
    print(f"check {len(tests) - failed}/{len(tests)}")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
