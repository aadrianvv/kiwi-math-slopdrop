import KiwiLean.R007.ExactFirstSeed

/-! Exact conditional price at an arbitrary integer area. This single
formula controls all positive Durfee cuts simultaneously, including
jagged and graphical barriers (and the empty/impossible tail). -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Seed
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

theorem seed_tail_price (B t : ℕ) :
    (uniformOn (Set.univ : Set (Fin (B+1)))) {j | t ≤ 2*j.val} =
      ((B+1 - ((t+1)/2) : ℕ) : ℝ≥0∞)/(B+1:ℕ) := by
  let S := (univ : Finset (Fin (B+1))).filter fun j => t ≤ 2*j.val
  have E : ({j : Fin (B+1) | t ≤ 2*j.val} : Set _) = (S : Set _) := by
    ext j
    simp [S]
  have F : S.image Fin.val = Ico ((t+1)/2) (B+1) := by
    ext i
    simp only [mem_image,mem_Ico,S,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨j,h,rfl⟩
      have hh := j.isLt
      omega
    · rintro ⟨h,iB⟩
      exact ⟨⟨i,iB⟩,by change t ≤ 2*i; omega,rfl⟩
  have card : S.card = B+1-((t+1)/2) := by
    rw [←card_image_of_injective S Fin.val_injective,F,Nat.card_Ico]
  rw [uniformOn_univ,E,Measure.count_apply_finset,card,Fintype.card_fin]

theorem exact_threshold_price {d : ℕ} (p : 0 < d) (q : Tilt) (v : ArrayPair d)
    (b : ℕ → ℕ) (b0 : b 0 = 0) (B : ℕ) :
    cond (pairLaw q d) (Set.range (place p v B)) {w | gapTests b ⟨d,w⟩} =
      ((B+1 - ((deficit v b B+1)/2) : ℕ):ℝ≥0∞)/(B+1:ℕ) := by
  rw [seed_law p q v B,Measure.map_apply (measurable_of_countable _)
    (Set.to_countable _).measurableSet]
  have E : place p v B ⁻¹' {w | gapTests b ⟨d,w⟩} =
      {j : Fin (B+1) | deficit v b B ≤ 2*j.val} := by
    ext j
    exact pass_iff p v b b0 B j
  rw [E,seed_tail_price]

#print axioms exact_threshold_price
end KiwiLean.R007.Switch.Seed
