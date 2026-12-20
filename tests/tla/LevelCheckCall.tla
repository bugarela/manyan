--------------------------- MODULE LevelCheckCall -----------------------------
(* How Manyan checks the levels of a call D(a) of D(p) == body without
   expanding it, as SANY does (manyan.c, check_levels_of, check_argument,
   check_temporal, args_level and expr_level; Specifying Systems, §17.2).

   The body is built from p, the leaves TRUE, x = 1 and x' = x (levels 0,
   1, 2) and the operators e', ENABLED e, {e}, []e, a /\ b and
   \E i \in r : b. Each operator bounds the level of its operands (' 1,
   ENABLED and { } 2, the range of a bounded quantifier 2) and the body
   obeys the rules of its shape: no [] of an action, no /\ of a temporal
   formula and an action, no temporal body over an action-level range.

   The definition is checked once, with p of level 0, and records the
   greatest level its argument may have: the least bound on the way down
   to each p (check_levels_of on K_BOUND), ENABLED starting again at 2.
   A call checks only its argument against that bound. Its level is the
   body's with p of level 0, raised to the argument's when p is used
   outside ENABLED and the temporal operators (args_level probes it as
   level 4). An ASSUME of the call must be of level 0.

   Expanding the call, the body with p replaced by a, must agree: the
   call's level is the expansion's, and the call passes the bounds exactly
   when the expansion does. The rules of shape SANY checks only where they
   are written, not at the call: D(p) == p /\ x' = x passes D([]x), whose
   expansion has the /\ SANY rejects written out. SANY also puts no bound
   on a p in a range, and passes D([]x) for D(p) == \E i \in p : TRUE;
   manyan.c bounds it at 2. *)
EXTENDS Naturals

CONSTANTS Bodies,   \* [op, args]: op "p", "c0", "v1", "a2", "prime", "enabled", "set", "always", "and", "exists"
          Actuals   \* the argument's levels, 0..3

VARIABLE c   \* [body, a]
vars == <<c>>

Max(x, y) == IF x > y THEN x ELSE y
Min(x, y) == IF x < y THEN x ELSE y

(* expr_level, p of level pl; 4 is args_level's probe. *)
RECURSIVE Lv(_, _)
Lv(e, pl) == CASE e.op = "p" -> pl
               [] e.op = "c0" -> 0
               [] e.op = "v1" -> 1
               [] e.op = "a2" -> 2
               [] e.op = "prime" -> Max(2, Lv(e.args[1], pl))
               [] e.op = "enabled" -> 1
               [] e.op = "always" -> 3
               [] e.op = "set" -> Lv(e.args[1], pl)
               [] OTHER -> Max(Lv(e.args[1], pl), Lv(e.args[2], pl))   \* and, exists

Cap(op) == CASE op = "prime" -> 1 [] op \in {"enabled", "set"} -> 2 [] OTHER -> 3

(* The operands' bounds (check_argument, and the ranges of the default
   case): an argument of level above its operator's bound is an error. *)
RECURSIVE Bounded(_, _)
Bounded(e, pl) ==
    CASE e.op \in {"p", "c0", "v1", "a2"} -> TRUE
      [] e.op = "exists" -> Lv(e.args[1], pl) <= 2 /\ Bounded(e.args[1], pl) /\ Bounded(e.args[2], pl)
      [] e.op = "and" -> Bounded(e.args[1], pl) /\ Bounded(e.args[2], pl)
      [] OTHER -> Lv(e.args[1], pl) <= Cap(e.op) /\ Bounded(e.args[1], pl)

(* The rules of shape: check_temporal and the connective's. *)
RECURSIVE Shaped(_, _)
Shaped(e, pl) ==
    CASE e.op \in {"p", "c0", "v1", "a2"} -> TRUE
      [] e.op = "always" -> Lv(e.args[1], pl) # 2 /\ Shaped(e.args[1], pl)
      [] e.op = "and" -> /\ {Lv(e.args[1], pl), Lv(e.args[2], pl)} # {2, 3}
                         /\ Shaped(e.args[1], pl) /\ Shaped(e.args[2], pl)
      [] e.op = "exists" -> /\ ~(Lv(e.args[2], pl) = 3 /\ Lv(e.args[1], pl) = 2)
                            /\ Shaped(e.args[1], pl) /\ Shaped(e.args[2], pl)
      [] OTHER -> Shaped(e.args[1], pl)

(* The greatest level of p's argument where the bound is max on the way
   down (the D_PARAM's level_max). *)
RECURSIVE PMax(_, _)
PMax(e, max) ==
    CASE e.op = "p" -> max
      [] e.op \in {"c0", "v1", "a2"} -> 3
      [] e.op = "prime" -> PMax(e.args[1], Min(1, max))
      [] e.op = "enabled" -> PMax(e.args[1], 2)
      [] e.op = "set" -> PMax(e.args[1], Min(2, max))
      [] e.op = "always" -> PMax(e.args[1], max)
      [] e.op = "exists" -> Min(PMax(e.args[1], Min(2, max)), PMax(e.args[2], max))
      [] e.op = "and" -> Min(PMax(e.args[1], max), PMax(e.args[2], max))

b == c.body
a == c.a

Defined == Bounded(b, 0) /\ Shaped(b, 0)
CallOK == Defined /\ a <= PMax(b, 3)
CallLevel == Max(Lv(b, 0), IF Lv(b, 4) = 4 THEN a ELSE 0)
AssumeOK == CallOK /\ CallLevel = 0

Init == c \in [body : Bodies, a : Actuals]
Next == UNCHANGED vars
Spec == Init /\ [][Next]_vars

(* The call's level is its expansion's. *)
SameLevel == CallOK => CallLevel = Lv(b, a)
(* A defined body passes the call's bound exactly when its expansion is
   within its operators' bounds. *)
SameBounds == Defined => (a <= PMax(b, 3)) = Bounded(b, a)
(* An ASSUME of the call passes exactly when its expansion is a constant
   within its bounds. *)
SameAssume == Defined => AssumeOK = (Bounded(b, a) /\ Lv(b, a) = 0)
================================================================================
