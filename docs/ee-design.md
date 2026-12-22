# `\EE` under `-strict`: design

`\EE h : F` hides `h`. A behavior satisfies it when, after adding
stuttering steps, some values of `h` along it make `F` hold: Lamport's
definition (49) in *The Temporal Logic of Actions*, which *Specifying
Systems* p. 315 says in prose (the formula on p. 316 adds no steps, and is
not followed). TLC has no check for it.

## Scope

`F` is a conjunction of initial predicates, `[]P` and `[][A]_v`, through
definitions, instances and further `\EE`: a safety property. `h` takes
finitely many values after any finite behavior. Everything else is an
error, never a verdict.

## Algorithm

Search the finished state graph breadth first with nodes `(s, H)`, `H` the
values `h` may have after the behavior that led to `s`.

1. For an initial state `s`, `H` is the values the initial predicates give,
   closed under step 3.
2. For a step `s -> t`, `H'` is every `h'` with `(s, h) -> (t, h')` allowed
   by the `[A]_v`, for `h` in `H`, closed under step 3.
3. `h` may step while the rest stutters: add every `h'` with
   `(t, h) -> (t, h')` allowed, until no more.
4. Values that fail a `[]P` are dropped. `H` empty: violated.

It decides the property. If every prefix of a behavior leaves `H` nonempty,
the tree of hidden histories over it is infinite and finitely branching,
so by König's lemma it has an infinite path: `h` for the whole behavior.
The fairness of `Spec` is not looked at, which is right only if `Spec` is
machine closed: then the finite behavior that empties `H` starts a fair
one. So with fairness every condition must be `WF` or `SF` of a subaction
of `Next`, which is checked on the graph (every step of the condition's
action from each state is a `Next` step), and there may be no constraint;
else `\EE` is refused.

The values come from Manyan's next-state generator: the hidden identifiers
are variables of the state that only this check has, and the visible
variables are given before `F` is read, so `F` is evaluated as a
next-state action is, assigning what is left.

## Counterexample

The shortest behavior after which no value is left, printed as TLC prints
an action property's, under `Temporal properties were violated: NAME.`
(exit 13). The values of `h` are not printed: none satisfy `F`.

## Limits

- 1024 values of `h` after one behavior. A counter stepping while the rest
  stutters is unbounded, though `\EE` may hold by never stepping it; that
  is reported, not decided.
- No `WF`, `SF` or `<>` in `F`. Fairness in `F` needs the complement of a
  Büchi automaton (the product of the graph with `F`'s tableau, then a
  language inclusion, not a fair-cycle search). A refinement mapping, or
  `h` as a real variable, checks those today.
- No `SYMMETRY`, `VIEW`, `-simulate`, `-dfid`, `-symbolic`.
- The number of nodes is up to the states times the subsets of `h`'s values.

## Open

- The oracle: `manyan-sem` does not decide `\EE`; the expected outputs of
  `tests/spec/liveness/strict_ee_*` are derived by hand and to be
  rechecked against it.
