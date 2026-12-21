------------------------- MODULE MCSemClosurePrimed -------------------------
(* Model of Manyan's evaluator and search (default run); source config MC_repaired_closure_primed.cfg of the
   Specular run on the semantics (2026-12-21). *)
\* expect: no error
EXTENDS SemMC
================================================================================
\* MC_hunt_closure_primed.cfg with every known defect repaired and MCKeptOnlyIfConstant on
\* Scenario 1, MC-1 (D-1, form ARG): a function over x', with x' assigned twice.
\* MCKeptOnlyIfConstant is off here: the wrong mark comes before the wrong read, so
\* with it on the run ends before a read is judged. MC_hunt_kept.cfg has it on.

SPECIFICATION MCSpec

CONSTANTS
    Vars = {"x"}
    Vals = {0, 1}
    Bindings = {"g"}
    BodyOf <- BodyClosurePrimed
    PermBindings = {}
    InfiniteDomain = TRUE
    Coverage = FALSE
    Simulating = FALSE
    Repairs = {"closure", "hit", "fast", "memo", "prime", "assign", "error", "region"}
    Components = {"Eval"}
    Models <- OneModel
    ReadForms <- FormsPrimedClosure
    MaxRead = 3
    MaxFast = 0
    MaxError = 0
    MaxLet = 1
    MaxAssign = 2
    MaxRegion = 0
    MaxCheck = 0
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
