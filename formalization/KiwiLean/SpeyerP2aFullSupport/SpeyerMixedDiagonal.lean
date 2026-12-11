module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedActualCharts

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {n : ℕ}

noncomputable def orderMeasureChart (s : FinOrder (n+1)) :
    RealZeroSum n ≃ₗ[ℝ] (Fin n → ℝ) :=
  measureChart _ (orderRow_independent s) (fun d hd => pairRows_pointed s s d (by rintro (i|i) <;> exact hd i))

theorem diagonal_vertex_bijection (s : FinOrder (n+1)) (d : RealZeroSum n)
    (hd : ∀ i, orderRow s i d ≠ 0) :
    let a := pairRows s s
    let b := pairLevels s d
    ∃ (x : Vertices a b), (∀ y : Vertices a b, y=x) ∧
      ∃ e : Fin n ≃ ↥(active a b x.val), ∀ i,
        (pairEdgeLeft s s (e i).val = s i.castSucc ∧ pairEdgeRight s s (e i).val = s i.succ) := by
  intro a b
  let C := orderMeasureChart s
  let rhs (i : Fin n) := max 0 (orderRow s i d)
  let v := C.symm rhs
  have E (i : Fin n) : orderRow s i v = rhs i := congrFun (C.apply_symm_apply rhs) i
  let out (i : Fin n) : Fin n ⊕ Fin n := if 0 < orderRow s i d then .inr i else .inl i
  have H (i : Fin n) : out i ∈ active a b v := by
    unfold out
    split <;> rename_i hh
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(E i).trans (max_eq_right hh.le)⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(E i).trans (max_eq_left (le_of_not_gt hh))⟩
  have hv : isCellVertex a b v := by
    constructor
    · rintro (i|i)
      · exact (le_max_left _ _).trans_eq (E i).symm
      · exact (le_max_right _ _).trans_eq (E i).symm
    · intro w hw
      apply pairRows_pointed s s w
      rintro (i|i) <;> obtain H' := hw (out i) (H i) <;>
        unfold out at H' <;> split at H' <;> exact H'
  let X : Vertices a b := ⟨v,hv⟩
  have hX (Y : Vertices a b) : Y=X := by
    apply Subtype.ext
    apply C.injective
    funext j
    by_contra hne
    let w := C.symm (celUnit j)
    have hW : w ≠ 0 := by
      intro H
      have E := congrFun (congrArg C H) j
      simp [w,celUnit] at E
    apply hW
    apply Y.property.2
    intro i hi
    have hj₁ : 0 ≤ orderRow s j Y.val := Y.property.1 (.inl j)
    have hj₂ : orderRow s j d ≤ orderRow s j Y.val := Y.property.1 (.inr j)
    have hj : rhs j < orderRow s j Y.val := lt_of_le_of_ne (max_le hj₁ hj₂)
      (fun H => hne (H.symm.trans (E j).symm))
    cases i with
    | inl i =>
      have hi' : orderRow s i Y.val = 0 := (Finset.mem_filter.mp hi).2
      have H : i ≠ j := by rintro rfl; exact (not_lt_of_ge (le_max_left _ _)) (hi' ▸ hj)
      exact (congrFun (C.apply_symm_apply (celUnit j)) i).trans (by simp [celUnit,Ne.symm H])
    | inr i =>
      have hi' : orderRow s i Y.val = orderRow s i d := (Finset.mem_filter.mp hi).2
      have H : i ≠ j := by rintro rfl; exact (not_lt_of_ge (le_max_right _ _)) (hi' ▸ hj)
      exact (congrFun (C.apply_symm_apply (celUnit j)) i).trans (by simp [celUnit,Ne.symm H])
  refine ⟨X,hX,?_⟩
  let g (i : Fin n) : ↥(active a b v) := ⟨out i,H i⟩
  have P (i : Fin n) : Sum.elim (fun k : Fin n => k) (fun k : Fin n => k) (out i) = i := by
    unfold out; split <;> rfl
  have hi : Function.Injective g := fun i j he => by
    have HH := congrArg (fun p : ↥(active a b v) => Sum.elim id id p.val) he
    exact (P i).symm.trans (HH.trans (P j))
  have hs : Function.Surjective g := by
    rintro ⟨i,hi⟩
    cases i with
    | inl i =>
      have A : orderRow s i v=0 := (Finset.mem_filter.mp hi).2
      have H₀ : ¬0<orderRow s i d := by
        intro H₀
        exact H₀.ne' ((max_eq_right H₀.le).symm.trans ((E i).symm.trans A))
      exact ⟨i,Subtype.ext (by simp [g,out,H₀])⟩
    | inr i =>
      have A : orderRow s i v=orderRow s i d := (Finset.mem_filter.mp hi).2
      have H₀ : 0<orderRow s i d := by
        by_contra! h
        exact hd i (A.symm.trans ((E i).trans (max_eq_left h)))
      exact ⟨i,Subtype.ext (by simp [g,out,H₀])⟩
  refine ⟨Equiv.ofBijective g ⟨hi,hs⟩,fun i => ?_⟩
  change pairEdgeLeft s s (out i) = _ ∧ pairEdgeRight s s (out i) = _
  unfold out
  split <;> exact ⟨rfl,rfl⟩

#print axioms diagonal_vertex_bijection
end KiwiLean.Speyer.Structure.Cells
