import Lean.Elab.Term
/-! An explicitly typed application elaborator for large dependent page records.
Each argument is elaborated independently; the ordinary Lean kernel still checks
the entire resulting application, with exactly the original proposition. -/
open Lean Elab
elab "metadataApp% " fn:term:max " [" args:term,* "]" : term => do
  let f ← Term.elabTerm fn none
  let xs ← args.getElems.mapM fun t => do
    if t.isIdent then
      if let some d := (← getLCtx).findFromUserName? t.getId then
        return d.toExpr
    Term.elabTerm t none
  return mkAppN f xs
private theorem metadataNatSymm (a b : Nat) (e : a = b) : b = a := e.symm
example (a b : Nat) (e : a = b) : b = a :=
  metadataApp% metadataNatSymm [a, b, e]
