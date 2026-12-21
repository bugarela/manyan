---------------------------- MODULE MCSemHuntKept ---------------------------
(* Model of Manyan's evaluator and search (default run); source config MC_hunt_kept.cfg of the
   Specular run on the semantics (2026-12-21). *)
\* expect: MCKeptOnlyIfConstant violated
EXTENDS SemMC
================================================================================
\* Scenario 1: bindings marked as reading no state, of every body at once.

SPECIFICATION MCSpec

CONSTANTS
    Vars = {"x"}
    Vals = {0, 1}
    Bindings = {"a", "b", "g", "k"}
    BodyOf <- BodyKept
    PermBindings = {}
    InfiniteDomain = FALSE
    Coverage = FALSE
    Simulating = FALSE
    Repairs = {}
    Components = {"Eval"}
    Models <- OneModel
    ReadForms <- FormsKept
    MaxRead = 2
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
    MCKeptOnlyIfConstant
    MCEvalStructure
    MCAbortRestores
    MCNoDanglingValue

CHECK_DEADLOCK FALSE
