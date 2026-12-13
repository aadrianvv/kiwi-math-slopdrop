import KiwiLean.P5e.TimeCharge

/-! Final charging inequality at R-adic time scales. The geometric
hypothesis specifies the two exceptional families uniformly in monotone sets. -/
namespace KiwiLean.P5e.Visits
open Real MeasureTheory Filter Finset Branching
open scoped ENNReal Topology
noncomputable section

def timeCells (R : ℕ) (E : Set ℝ) : Finset ℕ := by
  classical
  exact (range (R^2)).filter (fun i => ∃ t ∈ E,
    i/((R^2:ℕ):ℝ) ≤ t ∧ t ≤ ((i:ℝ)+1)/((R^2:ℕ):ℝ))

/-- If the spatial covering exponent is strictly below log R, then
the R²-adic time count saves a uniform positive power. -/
theorem PlanarLaw.join_charge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ → Plane} (H : PlanarLaw X μ)
    {R : ℕ} (hR : 1 < R) {a b : ℝ} (ha : a < log (R:ℝ)) (hb : b < log (R:ℝ))
    (eligible : Ω → Set ℝ → Prop)
    (h : ∀ᵐ ω ∂μ, ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ n : ℕ in atTop,
      ∀ E : Set ℝ, eligible ω E →
      ∃ (sparse : Finset ℕ) (cover : Finset Plane),
      ((sparse.card:ℝ) ≤ A * exp (a*n)) ∧ ((cover.card:ℝ) ≤ B * exp (b*n)) ∧
      timeCells (R^n) E ⊆ sparse ∪ cover.biUnion (fun p => occupied (R^n) p (X ω))) :
    ∃ c < log (R:ℝ), ∀ᵐ ω ∂μ, ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop,
      ∀ E : Set ℝ, eligible ω E → ((timeCells (R^n) E).card:ℝ) ≤ K * exp (c*n) := by
  let c := (max a b + log (R:ℝ))/2
  have hm : max a b < log (R:ℝ) := max_lt_iff.mpr ⟨ha,hb⟩
  have hac : a < c := (le_max_left a b).trans_lt (by dsimp [c]; linarith)
  have hbc : b < c := (le_max_right a b).trans_lt (by dsimp [c]; linarith)
  obtain ⟨C,hC,hq⟩ := PlanarLaw.eventual_charge H hR
  refine ⟨c,by dsimp [c]; linarith,?_⟩
  filter_upwards [h,hq] with ω hh hqω
  obtain ⟨A,B,hA,hB,hω⟩ := hh
  obtain ⟨e,he,habs⟩ := absorb_polynomial (k := 2) hac hbc hA.le (mul_nonneg hB.le hC.le)
  refine ⟨A+B*C,by positivity,?_⟩
  filter_upwards [hω,hqω,habs] with n hn hqn heq
  intro E hE
  obtain ⟨sparse,cover,hs,hcover,hmem⟩ := hn E hE
  refine (charged_union _ _ _ _ (C*(n:ℝ)^2) hmem (fun p _ => hqn p)).trans ?_
  refine (add_le_add hs (mul_le_mul_of_nonneg_right hcover (by positivity))).trans ?_
  calc
    _ = A * exp (a*n) + B*C * (n:ℝ)^2 * exp (b*n) := by ring
    _ ≤ (A+B*C) * exp (e*n) := heq
    _ ≤ (A+B*C) * exp (c*n) := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right he.le (Nat.cast_nonneg n))) (by positivity)

#print axioms PlanarLaw.join_charge
end
end KiwiLean.P5e.Visits
