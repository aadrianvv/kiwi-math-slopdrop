import KiwiLean.S0004.SquareCoefficient
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card

/-! Finite-difference polarization of a rectangular product volume. First take
the differences in the coordinate squares, then the repeated diagonal body.
Only complementary assignment pairs have the surviving highest degree. -/
namespace KiwiLean.S0004
open Finset
open scoped BigOperators
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

noncomputable def squareDifferences : List ι → (Finset ι → ℝ) → Finset ι → ℝ
  | [], f, B => f B
  | i::A, f, B => squareDifferences A f (insert i B) - squareDifferences A f B

omit [Fintype ι] in
lemma squareDifferences_sum {κ : Type*} (A : List ι) (D : Finset κ) (f : κ → Finset ι → ℝ) (B : Finset ι) :
    squareDifferences A (fun B => ∑ j ∈ D, f j B) B = ∑ j ∈ D, squareDifferences A (f j) B := by
  induction A generalizing B with
  | nil => rfl
  | cons i A ih => simp only [squareDifferences,ih,Finset.sum_sub_distrib]

omit [Fintype ι] in
lemma squareDifferences_indicator (A : List ι) (hA : A.Nodup) (D B : Finset ι)
    (hAB : ∀ i ∈ A, i∉B) (v : ℝ) :
    squareDifferences A (fun B => if D ⊆ B then v else 0) B =
      if A.toFinset ⊆ D ∧ D ⊆ B ∪ A.toFinset then v else 0 := by
  induction A generalizing B with
  | nil => simp [squareDifferences]
  | cons i A ih =>
    obtain ⟨hi,hnd⟩ := List.nodup_cons.mp hA
    have hiB := hAB i (List.mem_cons_self ..)
    have hAB' (j) (hj : j∈A) := hAB j (List.mem_cons_of_mem _ hj)
    have hABi (j) (hj : j∈A) : j∉insert i B := by
      intro h; rcases Finset.mem_insert.mp h with rfl | hh
      · exact hi hj
      · exact hAB' j hj hh
    simp only [squareDifferences,ih hnd (insert i B) hABi,ih hnd B hAB',List.toFinset_cons,
      Finset.insert_subset_iff]
    have hu : insert i B ∪ A.toFinset = B ∪ insert i A.toFinset := by
      ext j; simp only [Finset.mem_union,Finset.mem_insert]; tauto
    rw [hu]
    by_cases hAD : A.toFinset ⊆ D
    · by_cases hiD : i∈D
      · have hb : ¬ D⊆B∪A.toFinset := by
          intro h; rcases Finset.mem_union.mp (h hiD) with hb | ha
          · exact hiB hb
          · exact hi (List.mem_toFinset.mp ha)
        simp [hAD,hiD,hb]
      · have hh : D ⊆ B ∪ insert i A.toFinset ↔ D ⊆ B ∪ A.toFinset := by
          constructor
          · intro h j hj
            rcases Finset.mem_union.mp (h hj) with hb | hh
            · exact Finset.mem_union_left _ hb
            · rcases Finset.mem_insert.mp hh with rfl | hh
              · exact (hiD hj).elim
              · exact Finset.mem_union_right _ hh
          · exact fun h => h.trans (Finset.union_subset_union_right (Finset.subset_insert ..))
        simp only [hh]
        simp [hAD,hiD]
    · simp [hAD]

/-- The box-square polarization kills exactly the pairs with a common retained
coordinate. This is the cancellation required before taking the diagonal difference. -/
theorem squareDifferences_assignments (l : List ι) (h : l.Nodup) (hu : l.toFinset=Finset.univ)
    (a : Finset ι → Finset ι → ℝ) :
    squareDifferences l (fun B => ∑ S : Finset ι, ∑ T : Finset ι,
      if Sᶜ ∪ Tᶜ ⊆ B then a S T else 0) ∅ =
      ∑ S : Finset ι, ∑ T : Finset ι, if Disjoint S T then a S T else 0 := by
  simp only [squareDifferences_sum,squareDifferences_indicator l h _ ∅ (by simp),hu,
    Finset.empty_union,Finset.subset_univ,and_true]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
  have he : Finset.univ ⊆ Sᶜ ∪ Tᶜ ↔ Disjoint S T := by
    rw [Finset.disjoint_left]
    constructor
    · intro h j hs ht
      rcases Finset.mem_union.mp (h (Finset.mem_univ j)) with h | h
      · exact (Finset.mem_compl.mp h) hs
      · exact (Finset.mem_compl.mp h) ht
    · intro h j _
      by_cases hj : j∈S
      · exact Finset.mem_union_right _ (Finset.mem_compl.mpr (h hj))
      · exact Finset.mem_union_left _ (Finset.mem_compl.mpr hj)
  simp only [he]

lemma disjoint_card_lt_or_compl (s t : Finset ι) (h : Disjoint s t) :
    t=sᶜ ∨ s.card+t.card<Fintype.card ι := by
  have ht : t ⊆ sᶜ := fun j hj => Finset.mem_compl.mpr fun hs => Finset.disjoint_left.mp h hs hj
  by_cases he : t=sᶜ
  · exact Or.inl he
  · have hh : t.card < sᶜ.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨ht,he⟩)
    have hcard := Finset.card_add_card_compl s
    omega

/-- The derivative-like factorial multiplier is the *actual* polarized-volume
normalization. A disjoint but non-complementary pair has insufficient diagonal
degree and disappears. -/
theorem diagonalDifferences_assignments (a : Finset ι → Finset ι → ℝ) :
    ((fwdDiff (1 : ℝ))^[Fintype.card ι] (fun q : ℝ => ∑ S : Finset ι, ∑ T : Finset ι,
        if Disjoint S T then a S T * q^(S.card+T.card) else 0)) 0 =
      (Fintype.card ι).factorial * ∑ S : Finset ι, a S Sᶜ := by
  classical
  let g (s t : Finset ι) : ℝ → ℝ := if Disjoint s t then a s t • (fun q : ℝ => q^(s.card+t.card)) else 0
  have hg (q : ℝ) (s t : Finset ι) : g s t q = if Disjoint s t then a s t*q^(s.card+t.card) else 0 := by
    by_cases h : Disjoint s t <;> simp [g,h]
  change ((fwdDiff (1 : ℝ))^[Fintype.card ι] (fun q : ℝ => ∑ S : Finset ι, ∑ T : Finset ι,
    if Disjoint S T then a S T*q^(S.card+T.card) else 0)) 0 = _
  have he : (fun q : ℝ => ∑ S : Finset ι, ∑ T : Finset ι, if Disjoint S T then a S T*q^(S.card+T.card) else 0) =
      ∑ S : Finset ι, ∑ T : Finset ι, g S T := by ext q; simp only [Finset.sum_apply,hg]
  rw [he]
  simp only [fwdDiff_iter_finsetSum,Finset.sum_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_eq_single sᶜ]
  · simp only [g,disjoint_compl_right,ite_true,Finset.card_add_card_compl,fwdDiff_iter_const_smul,
      fwdDiff_iter_eq_factorial,Pi.smul_apply,smul_eq_mul]
    simp [mul_comm]
  · intro t _ ht
    by_cases h : Disjoint s t
    · have hlt := (disjoint_card_lt_or_compl s t h).resolve_left ht
      simp [g,h,fwdDiff_iter_const_smul,fwdDiff_iter_pow_eq_zero_of_lt hlt]
    · simp [g,h,fwdDiff_iter_eq_sum_shift]
  · simp

#print axioms squareDifferences_assignments
#print axioms diagonalDifferences_assignments

end KiwiLean.S0004
