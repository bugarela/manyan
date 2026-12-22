
/-! What a `NAME.check.lean` states a premise with: `ev`'s result against a
set's elements, as written (`Val` has no `==`). -/
namespace Premise
open Manyanlib.Ref
partial def sh : Val → String
  | .bool b => toString b
  | .int i => toString i
  | .str s => s.quote
  | .model m => m
  | .set l => "{" ++ ",".intercalate (l.map sh) ++ "}"
  | .fcn g => "(" ++ ",".intercalate (g.map fun p => sh p.1 ++ ":" ++ sh p.2) ++ ")"
  | .lazy _ => "lazy"
def gives (r : Manyanlib.Ref.M Val) (vs : List Val) : Bool := match r with
  | .ok (.set w) => sh (.set w) == sh (.set vs)
  | _ => false
def shown (r : Manyanlib.Ref.M Val) : String := match r with
  | .ok v => sh v
  | .error _ => "error"
end Premise
