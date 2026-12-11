module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedRefinementProduct

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {n : ℕ}

noncomputable def fiberPositions (s : FinOrder (n+1)) (x : RealZeroSum n) (k : levelsOf s x) :
    Finset (Fin (n+1)) := Finset.univ.filter (fun i => levelAt s x i=k)

theorem fiberPositions_nonempty (s : FinOrder (n+1)) (x : RealZeroSum n) (k : levelsOf s x) :
    (fiberPositions s x k).Nonempty := by
  obtain ⟨i,hi⟩ := k.property
  refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Subtype.ext hi⟩⟩

noncomputable def fiberLo (s : FinOrder (n+1)) (x : RealZeroSum n) (k : levelsOf s x) : Fin (n+1) :=
  (fiberPositions s x k).min' (fiberPositions_nonempty s x k)

noncomputable def fiberHi (s : FinOrder (n+1)) (x : RealZeroSum n) (k : levelsOf s x) : Fin (n+1) :=
  (fiberPositions s x k).max' (fiberPositions_nonempty s x k)

theorem fiber_interval (s : FinOrder (n+1)) (x : RealZeroSum n) (hs : refinesPoint s x)
    (k : levelsOf s x) (j : Fin (n+1)) :
    levelAt s x j=k ↔ fiberLo s x k ≤ j ∧ j ≤ fiberHi s x k := by
  constructor
  · intro H
    exact ⟨Finset.min'_le (fiberPositions s x k) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩),
      Finset.le_max' (fiberPositions s x k) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩)⟩
  · rintro ⟨h₁,h₂⟩
    have H₁ := Finset.min'_mem (fiberPositions s x k) (fiberPositions_nonempty s x k)
    have H₂ := Finset.max'_mem (fiberPositions s x k) (fiberPositions_nonempty s x k)
    have L := congrArg Subtype.val (Finset.mem_filter.mp H₁).2
    have U := congrArg Subtype.val (Finset.mem_filter.mp H₂).2
    exact Subtype.ext (le_antisymm ((hs h₁).trans_eq L) (U.symm.trans_le (hs h₂)))

noncomputable def fiberSpan (s : FinOrder (n+1)) (x : RealZeroSum n) (k : levelsOf s x) :=
  (fiberHi s x k).val-(fiberLo s x k).val

theorem fiber_lo_le_hi (s : FinOrder (n+1)) (x : RealZeroSum n) (k : levelsOf s x) :
    fiberLo s x k ≤ fiberHi s x k :=
  Finset.min'_le _ _ (Finset.max'_mem _ _)

noncomputable def fiberOffsetEquiv (s : FinOrder (n+1)) (x : RealZeroSum n) (hs : refinesPoint s x)
    (k : levelsOf s x) :
    Fin (fiberSpan s x k+1) ≃ {j : Fin (n+1) // levelAt s x j=k} where
  toFun i := by
    have H := fiber_lo_le_hi s x k
    change (fiberLo s x k).val ≤ (fiberHi s x k).val at H
    have K := (fiberHi s x k).isLt
    have I := i.isLt
    unfold fiberSpan at I
    let j : Fin (n+1) := ⟨(fiberLo s x k).val+i.val,by omega⟩
    exact ⟨j,(fiber_interval s x hs k j).mpr (by
      change (fiberLo s x k).val ≤ j.val ∧ j.val ≤ (fiberHi s x k).val
      dsimp [j]; omega)⟩
  invFun j := by
    have H := (fiber_interval s x hs k j.val).mp j.property
    change (fiberLo s x k).val ≤ j.val.val ∧ j.val.val ≤ (fiberHi s x k).val at H
    refine ⟨j.val.val-(fiberLo s x k).val,?_⟩
    unfold fiberSpan
    omega
  left_inv i := by
    apply Fin.ext
    dsimp
    omega
  right_inv j := by
    apply Subtype.ext
    apply Fin.ext
    have H := (fiber_interval s x hs k j.val).mp j.property
    change (fiberLo s x k).val ≤ j.val.val ∧ j.val.val ≤ (fiberHi s x k).val at H
    dsimp
    omega

#print axioms fiberOffsetEquiv
end KiwiLean.Speyer.Structure.Cells
