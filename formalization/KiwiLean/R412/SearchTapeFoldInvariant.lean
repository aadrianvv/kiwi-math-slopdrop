import KiwiLean.R412.SearchTapeFiniteRound

/-! Quantify the stored-state invariant only on the executed history, at the exact prefix length. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open PrivateGrid
theorem forwardCells_invariant {γ δ:Type} (f:γ→ℕ→δ→Guarded γ×ℕ) (s:γ) (Good:ℕ→γ→Prop)
    (start:Good 0 s) (step:∀k p,Good k p→∀x v,(f p k x).1=some (some v)→Good (k+1) v)
    (k:ℕ) (w:Fin k→δ) (z:γ) (live:(forwardCells f s k w).1=some (some z)):Good k z := by
  induction k generalizing z with
  | zero=>have E:s=z:=Option.some.inj (Option.some.inj live);exact E ▸ start
  | succ k ih=>
    let rest:=fun i:Fin k=>w i.succ
    cases C:(forwardCells f s k rest).1 with
    | none=>simp [forwardCells,rest,C] at live
    | some u=>cases u with
      | none=>simp [forwardCells,rest,C] at live
      | some p=>
        apply step k p (ih rest p C) (w 0) z
        simpa [forwardCells,rest,C] using live

#print axioms forwardCells_invariant
end KiwiLean.R412.BitWork
