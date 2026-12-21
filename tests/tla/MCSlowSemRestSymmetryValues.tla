--------------------- MODULE MCSlowSemRestSymmetryValues --------------------
(* Model of Manyan's evaluator and search (slow: tla_check.py --slow); source config MC_rest_symmetry_values.cfg of the
   Specular run on the semantics (2026-12-21). *)
\* expect: no error
EXTENDS SemMC
================================================================================
\* MC_hunt_symmetry_values.cfg without MCEveryClassRepresented, which it violates
\* Scenario 3, MC-6 (CR-3): the same sets where one value is not a model value.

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
    Models <- SymmetryValues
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
    MCStepLabelTrue
    MCReachableViolationReported
    MCDroppedSetHasNoEffect
    MCSearchStructure

CHECK_DEADLOCK FALSE
