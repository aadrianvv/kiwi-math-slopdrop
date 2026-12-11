module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedFiberOrders

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {n : ℕ}

abbrev levelsOf (s : FinOrder (n+1)) (x : RealZeroSum n) := range (fun i => x.val (s i))
def levelAt (s : FinOrder (n+1)) (x : RealZeroSum n) (i : Fin (n+1)) : levelsOf s x :=
  ⟨x.val (s i),mem_range_self i⟩

noncomputable def refining_perm_equiv (s : FinOrder (n+1)) (x : RealZeroSum n) (hs : refinesPoint s x) :
    {t : FinOrder (n+1) // refinesPoint t x} ≃
      {p : Equiv.Perm (Fin (n+1)) // ∀ i, levelAt s x (p i)=levelAt s x i} where
  toFun t := ⟨t.val.trans s.symm,fun i => by
    apply Subtype.ext
    change x.val (s (s.symm (t.val i))) = x.val (s i)
    rw [s.apply_symm_apply]
    exact refining_values_equal t.val s x t.property hs i⟩
  invFun p := ⟨p.val.trans s,fun i j h => by
    have H₁ := congrArg Subtype.val (p.property i)
    have H₂ := congrArg Subtype.val (p.property j)
    change x.val (s (p.val j)) ≤ x.val (s (p.val i))
    change x.val (s (p.val i)) = x.val (s i) at H₁
    change x.val (s (p.val j)) = x.val (s j) at H₂
    rw [H₁,H₂]
    exact hs h⟩
  left_inv t := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact s.apply_symm_apply _
  right_inv p := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    exact s.symm_apply_apply _

noncomputable def refining_fiber_equiv (s : FinOrder (n+1)) (x : RealZeroSum n) (hs : refinesPoint s x) :
    {t : FinOrder (n+1) // refinesPoint t x} ≃
      (∀ k : levelsOf s x, Equiv.Perm {i // levelAt s x i=k}) :=
  (refining_perm_equiv s x hs).trans (preserveFiberEquiv (levelAt s x))

#print axioms refining_fiber_equiv
end KiwiLean.Speyer.Structure.Cells
