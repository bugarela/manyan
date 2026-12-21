----------------------------- MODULE MCSemLasso -----------------------------
(* Model of Manyan's evaluator and search (default run); source config MC_rest_lasso.cfg of the
   Specular run on the semantics (2026-12-21). *)
\* expect: no error
EXTENDS SemMC
================================================================================
\* MC_hunt_lasso.cfg without MCStepLabelTrue, which it violates
\* Scenario 3, MC-7 (D-26): the actions a printed lasso names, under symmetry and
\* under a view.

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
    Repairs = {}
    Components = {"Search"}
    Models <- LassoModels
    ReadForms <- FormsDef
    MaxRead = 0
    MaxFast = 0
    MaxError = 0
    MaxLet = 0
    MaxAssign = 0
    MaxRegion = 0
    MaxCheck = 0
    MaxFp = 0
    MaxExpand = 0
    MaxLive = 0

INVARIANTS
    MCEveryClassRepresented
    MCReachableViolationReported
    MCDroppedSetHasNoEffect
    MCSearchStructure

CHECK_DEADLOCK FALSE
