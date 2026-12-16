"""Every assumption of TLC's ValueSemanticsAssume holds, as with TLC, but
those where Manyan answers and TLC gives up, by decision.

usage: value_semantics.py MANYAN

The module and the cases it instances are TLC's test models, ported to
tests/lint/sany/test-model; TLAPS proves each case in their
ValueSemanticsTheorems. Its AssertError assumptions hold where TLC gives
up with the message they name; DECIDED are those where Manyan gives the
value instead, the one TLAPS proves, as Specifying Systems 16.1 binds a
tuple of names (tests/spec/values/tuple_bound_function.tla,
tuple_binders_left_out.tla): each is checked to hold. OTHERWISE are those
where Manyan gives up too, with another of TLC's errors: a CHOOSE of no
witness, where TLC's is the set's arity.
"""
import re
import shlex
import subprocess
import sys
import tempfile
from pathlib import Path

MODELS = Path(__file__).parent / "lint/sany/test-model"
DECIDED = {
    "CardLazyPredTupleArity", "ChooseTupleEmptyBeforePair", "ChooseTupleExtensional",
    "ChooseTupleMixedAll", "ChooseTupleShort", "ChooseTupleShortBeforeTriple",
    "ChooseTupleSkipPredicate", "ChooseTupleUnaryEmpty", "ChooseTupleWrongArityBeforeWitness",
    "EnumEqLazyPredTupleLong", "ExistsMultiTupleBothLong", "ExistsMultiTupleBothMixed",
    "ExistsMultiTupleFcn", "ExistsMultiTupleFirstLong", "ExistsMultiTupleFirstShort",
    "ExistsMultiTupleMixed", "ExistsMultiTupleNestedEquiv", "ExistsMultiTupleSecondFcn",
    "ExistsMultiTupleSecondLong", "ExistsMultiTupleSecondMixed", "ExistsMultiTupleSecondOfTwoLong",
    "ExistsMultiTupleSecondShort", "ExistsMultiTupleSecondSkipPredicate",
    "ExistsMultiTupleSkipPredicate", "ExistsTupleEmpty", "ExistsTupleFcn",
    "ExistsTupleFilterEquiv", "ExistsTupleLong", "ExistsTupleMixed", "ExistsTupleShort",
    "ExistsTupleSkipPredicate", "FPFcnTupleConstantLong", "FPLazyPredTupleArity",
    "FcnMultiTupleLongDomain", "FcnTupleConstantApplyLong", "FcnTupleConstantApplyShort",
    "FcnTupleConstantEmptyTuple", "FcnTupleConstantLong", "FcnTupleConstantMixed",
    "FcnTupleConstantNested", "FcnTupleConstantShort", "FcnTupleLongDomain", "FcnTupleMixedDomain",
    "FcnTupleShortDomain", "ForallMultiTupleBothLong", "ForallMultiTupleFcn",
    "ForallMultiTupleFirstLong", "ForallMultiTupleFirstShort", "ForallMultiTupleMixed",
    "ForallMultiTupleNestedEquiv", "ForallMultiTupleSecondLong", "ForallMultiTupleSecondMixed",
    "ForallMultiTupleSkipPredicate", "ForallTupleFcn", "ForallTupleFilterEquiv", "ForallTupleLong",
    "ForallTupleMixed", "ForallTupleShort", "ForallTupleSkipPredicate", "LazyPredTupleFcnLong",
    "LazyPredTupleLong", "LazyPredTupleLongNotMember", "LazyPredTupleNested",
    "LazyPredTupleSeqEmpty", "LazyPredTupleSeqLong", "LazyPredTupleSeqShort",
    "LazyPredTupleSeqSkipPredicate", "LazyPredTupleShort", "LazyPredTupleShortNotMember",
    "MapTupleConstantEmptyTuple", "MapTupleConstantLong", "MapTupleConstantMixed",
    "MapTupleConstantShort", "MapTupleFcn", "PredTupleNonSequenceFcn",
    "PredTupleNonSequenceFcnSparse"}
OTHERWISE = {"ChooseTupleNoWitnessEq"}


def main():
    engine = shlex.split(sys.argv[1])
    engine[0] = str(Path(engine[0]).resolve())
    parts = re.split(r"\n(?=ASSUME )", (MODELS / "ValueSemanticsAssume.tla").read_text())
    kept, decided = [], 0
    for p in parts:
        named = set(re.findall(r"\w+", p)) if p.startswith("ASSUME AssertError(") else set()
        if named & DECIDED:
            kept.append(f"ASSUME {(named & DECIDED).pop()}")
            decided += 1
        elif not named & OTHERWISE:
            kept.append(p)
    if decided != len(DECIDED) or len(parts) - len(kept) != len(OTHERWISE):
        sys.exit(f"value semantics: {decided} assumptions decided, not {len(DECIDED)}")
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
