---------------------- MODULE MCSlowSemRepairedClosure ----------------------
(* Model of Manyan's evaluator and search (slow: tla_check.py --slow); source config MC_repaired_closure.cfg of the
   Specular run on the semantics (2026-12-21). *)
\* expect: no error
EXTENDS SemMC
================================================================================
\* MC_hunt_closure.cfg with every known defect repaired and MCKeptOnlyIfConstant on
\* Scenario 1, MC-1 (D-1): a function over x bound by a LET, applied and used
\* whole, unprimed and primed, in Init, Next and the checks of a step.
\* MCKeptOnlyIfConstant is off here: the wrong mark comes before the wrong read, so
\* with it on the run ends before a read is judged. MC_hunt_kept.cfg has it on.

SPECIFICATION MCSpec

CONSTANTS
    Vars = {"x"}
    Vals = {0, 1}
    Bindings = {"g"}
    BodyOf <- BodyClosure
    PermBindings = {}
    InfiniteDomain = FALSE
    Coverage = FALSE
    Simulating = FALSE
    Repairs = {"closure", "hit", "fast", "memo", "prime", "assign", "error", "region"}
    Components = {"Eval"}
    Models <- OneModel
    ReadForms <- FormsClosure
    MaxRead = 3
    MaxFast = 0
    MaxError = 0
    MaxLet = 2
    MaxAssign = 2
    MaxRegion = 0
    MaxCheck = 1
    MaxFp = 0
    MaxExpand = 1
    MaxLive = 0

INVARIANTS
    MCReadIsDenotation
    MCHitIsRecompute
    MCPermHoldIsRecompute
    MCEvalStructure
    MCAbortRestores
    MCNoDanglingValue
    MCKeptOnlyIfConstant

CHECK_DEADLOCK FALSE
