import KiwiLean.R404.Dec24ShapeWeightedRead

/-! R404 / K1613, §2 (2). The weighted Fourier summation uses the *same*
unmarked shortage for every tuple. Countably many original circuit records
are allowed. Signed weights may cancel on the left but their absolute
positive spatial observable is kept inside the shortage on the right. -/
noncomputable section
open Set MeasureTheory Filter Function Finset
open scoped ENNReal Classical BigOperators
namespace KiwiLean.R404.Shape
variable {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι] {μ : Measure Ω}
  {T : ι → Set Ω} {S : Set Ω} {F : Ω → ℂ} {g : Ω → ℝ} {a : ℝ} {m : ℕ}

theorem countable_marked_damping (me : ∀ i, MeasurableSet (T i))
    (pd : Pairwise (Disjoint on T)) (cov : (⋃ i, T i) = S)
    (hi : IntegrableOn F S μ) (hj : IntegrableOn g S μ) (gp : ∀ ω, 0 ≤ g ω)
    (j : ι → ℕ) (ap : 0 ≤ a) (a1 : a ≤ 1)
    (rec : ∀ i, ‖∫ ω in T i, F ω ∂μ‖ ≤ (∫ ω in T i, g ω ∂μ) * a^(j i - m)) :
    ‖∫ ω in S, F ω ∂μ‖ ≤ ∑' i, (∫ ω in T i, g ω ∂μ) * a^(j i - m) := by
  have H := hasSum_integral_iUnion me pd (cov ▸ hi)
  have K := hasSum_integral_iUnion me pd (cov ▸ hj)
  rw [cov] at H K
  have wp (i : ι) : 0 ≤ ∫ ω in T i, g ω ∂μ := integral_nonneg gp
  have sm : Summable (fun i => (∫ ω in T i, g ω ∂μ) * a^(j i-m)) :=
    K.summable.of_nonneg_of_le (fun i => mul_nonneg (wp i) (pow_nonneg ap _))
      (fun i => mul_le_of_le_one_right (wp i) (pow_le_one₀ ap a1))
  have sn := sm.of_nonneg_of_le (fun i => norm_nonneg _) rec
  rw [← H.tsum_eq]
  exact (norm_tsum_le_tsum_norm sn).trans (sn.tsum_le_tsum rec sm)

theorem countable_marked_shortage (me : ∀ i, MeasurableSet (T i))
    (pd : Pairwise (Disjoint on T)) (cov : (⋃ i, T i) = S)
    (hi : IntegrableOn F S μ) (hj : IntegrableOn g S μ) (gp : ∀ ω, 0 ≤ g ω)
    (j : ι → ℕ) (ap : 0 ≤ a) (a1 : a ≤ 1) (N : ℕ)
    (rec : ∀ i, ‖∫ ω in T i, F ω ∂μ‖ ≤ (∫ ω in T i, g ω ∂μ) * a^(j i - m)) :
    ‖∫ ω in S, F ω ∂μ‖ ≤ (∫ ω in ⋃ i : {k // j k < N}, T i.val, g ω ∂μ) +
      (∫ ω in S, g ω ∂μ) * a^(N-m) := by
  let w (i : ι) := ∫ ω in T i, g ω ∂μ
  let B : Set ι := {i | j i < N}
  let b := B.indicator w
  have kw := hasSum_integral_iUnion me pd (cov ▸ hj)
  rw [cov] at kw
  have wp (i : ι) : 0 ≤ w i := integral_nonneg gp
  have sw : Summable w := kw.summable
  have sb : Summable b := sw.of_nonneg_of_le (fun i => indicator_nonneg (fun _ _ => wp _) i)
    (fun i => indicator_le_self' (fun _ _ => wp _) i)
  have summ : Summable (fun i => w i * a^(j i-m)) :=
    sw.of_nonneg_of_le (fun i => mul_nonneg (wp i) (pow_nonneg ap _))
      (fun i => mul_le_of_le_one_right (wp i) (pow_le_one₀ ap a1))
  have bsub : (⋃ i : B, T i.val) ⊆ S := by
    rw [←cov]; exact iUnion_subset fun i => subset_iUnion T i.val
  have bb := hasSum_integral_iUnion (fun i : B => me i.val)
    (fun (i k : B) h => pd (fun e => h (Subtype.ext e))) (hj.mono_set bsub)
  have bval : ∑' i, b i = ∫ ω in ⋃ i : B, T i.val, g ω ∂μ := by
    change ∑' i, (B.indicator w) i = _
    rw [← _root_.tsum_subtype]
    exact bb.tsum_eq
  have each (i : ι) : w i * a^(j i-m) ≤ b i + w i * a^(N-m) := by
    by_cases h : i ∈ B
    · rw [show b i = w i from indicator_of_mem h _]
      exact (mul_le_of_le_one_right (wp i) (pow_le_one₀ ap a1)).trans
        (le_add_of_nonneg_right (mul_nonneg (wp i) (pow_nonneg ap _)))
    · rw [show b i = 0 from indicator_of_notMem h _,zero_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ap a1
        (Nat.sub_le_sub_right (Nat.le_of_not_gt h) _)) (wp i)
  have cmp := summ.tsum_le_tsum each (sb.add (sw.mul_right _))
  rw [Summable.tsum_add sb (sw.mul_right _),tsum_mul_right,bval,
    show ∑' i, w i = ∫ ω in S, g ω ∂μ from kw.tsum_eq] at cmp
  exact (countable_marked_damping me pd cov hi hj gp j ap a1 rec).trans cmp

#print axioms countable_marked_damping
#print axioms countable_marked_shortage
end KiwiLean.R404.Shape
