---------------------------- MODULE MCSemRouting ----------------------------
(* Model of Manyan's evaluator and search (default run); source config MC_rest_routing.cfg of the
   Specular run on the semantics (2026-12-21). *)
\* expect: no error
EXTENDS SemMC
================================================================================
\* MC_hunt_routing.cfg without MCReachableViolationReported, which it violates
\* Scenario 4, MC-8 (D-31): a counter whose states or steps break P, under a
\* constraint, an action constraint or -simulate, with and without fairness and -strict.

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
    Models <- RoutingModels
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
    MCStepLabelTrue
    MCDroppedSetHasNoEffect
    MCSearchStructure

CHECK_DEADLOCK FALSE
