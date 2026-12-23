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
    let a:=forwardCells f s k rest
    change (match a.1 with | none=>(none,a.2+2) | some none=>(some none,a.2+2)
      | some (some p)=>((f p k (w 0)).1,a.2+(f p k (w 0)).2+4)).1=some (some z) at live
    cases C:a.1 with
    | none=>rw [C] at live;contradiction
    | some u=>cases u with
      | none=>rw [C] at live;contradiction
      | some p=>rw [C] at live;exact step k p (ih rest p C) (w 0) z live

#print axioms forwardCells_invariant
end KiwiLean.R412.BitWork
