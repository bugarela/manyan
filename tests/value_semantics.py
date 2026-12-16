"""Every assumption of TLC's ValueSemanticsAssume holds, as with TLC, but
those where Manyan answers and TLC gives up, by decision.

usage: value_semantics.py MANYAN

The module and the cases it instances are TLC's test models, ported to
tests/lint/sany/test-model; TLAPS proves each case in their
ValueSemanticsTheorems. Its AssertError assumptions hold where TLC gives
up with the message they name; DECIDED are those where Manyan gives the
value instead (tests/spec/values/tuple_bound_function.tla).
"""
import re
import shlex
import subprocess
import sys
import tempfile
from pathlib import Path

MODELS = Path(__file__).parent / "lint/sany/test-model"
DECIDED = {"ExistsTupleFcn", "ForallTupleFcn", "MapTupleFcn",
           "ExistsMultiTupleFcn", "ExistsMultiTupleSecondFcn", "ForallMultiTupleFcn"}


def main():
    engine = shlex.split(sys.argv[1])
    engine[0] = str(Path(engine[0]).resolve())
    parts = re.split(r"\n(?=ASSUME )", (MODELS / "ValueSemanticsAssume.tla").read_text())
    kept = [p for p in parts if not (p.startswith("ASSUME AssertError(") and set(re.findall(r"\w+", p)) & DECIDED)]
    if len(parts) - len(kept) != len(DECIDED):
        sys.exit(f"value semantics: {len(parts) - len(kept)} assumptions decided, not {len(DECIDED)}")
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / "ValueSemanticsAssume.tla").write_text("\n".join(kept))
        (Path(tmp) / "ValueSemanticsAssume.cfg").write_text("CONSTANT Model = Model\n")
        (Path(tmp) / "ValueSemanticsCases.tla").write_text((MODELS / "ValueSemanticsCases.tla").read_text())
        run = subprocess.run(engine + ["-nowarning", "ValueSemanticsAssume"], cwd=tmp, capture_output=True, text=True, timeout=300)
    held = run.returncode == 0 and "No error has been found" in run.stdout
    count = sum(p.startswith("ASSUME") for p in kept)
    print(f"value semantics {count:>13} assumptions {'hold' if held else 'do not hold'}")
    if not held:
        print(run.stdout[-2000:] + run.stderr[-2000:])
    sys.exit(not held)


main()
