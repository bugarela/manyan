--------------------- MODULE MCSlowSemRepairedCacheAbort --------------------
(* Model of Manyan's evaluator and search (slow: tla_check.py --slow); source config MC_repaired_cache_abort.cfg of the
   Specular run on the semantics (2026-12-21). *)
\* expect: no error
EXTENDS SemMC
================================================================================
\* MC_hunt_cache_abort.cfg with every known defect repaired and MCKeptOnlyIfConstant on
\* Scenario 2, MC-5: an error leaves compiled code, and the interpreter evaluates
\* the formula again. No function is read under a prime, so without repro/model-1. Finds repro/model-2.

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
    ReadForms <- FormsAbort
    MaxRead = 3
    MaxFast = 2
    MaxError = 1
    MaxLet = 0
    MaxAssign = 1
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
