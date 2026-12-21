----------------------- MODULE MCSlowSemRepairedCache -----------------------
(* Model of Manyan's evaluator and search (slow: tla_check.py --slow); source config MC_repaired_cache.cfg of the
   Specular run on the semantics (2026-12-21). *)
\* expect: no error
EXTENDS SemMC
================================================================================
\* MC_hunt_cache.cfg with every known defect repaired and MCKeptOnlyIfConstant on
\* Scenario 2: state_def, substitution_value and fr_kept across primes, assignments,
\* regions and two states. No binding, so Scenario 1 cannot be what is found.
\* Finds repro/model-1: fr_kept given back under an interpreted prime.

SPECIFICATION MCSpec

CONSTANTS
    Vars = {"x"}
    Vals = {0, 1}
    Bindings = {}
    BodyOf <- NoBodies
    PermBindings = {}
    InfiniteDomain = FALSE
    Coverage = FALSE
    Simulating = FALSE
    Repairs = {"closure", "hit", "fast", "memo", "prime", "assign", "error", "region"}
    Components = {"Eval"}
    Models <- OneModel
    ReadForms <- FormsCache
    MaxRead = 2
    MaxFast = 0
    MaxError = 0
    MaxLet = 0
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
    MCKeptOnlyIfConstant
    MCEvalStructure
    MCAbortRestores
    MCNoDanglingValue

CHECK_DEADLOCK FALSE
