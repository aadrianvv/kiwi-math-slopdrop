import KiwiLean.P5d.TailMoment

/-! Common second-moment bookkeeping. The scaled inequality
2 a b x y ≤ b² x² + a² y² avoids any independence assumptions
between the coarse statistic and the largest local statistic. -/
namespace KiwiLean.P5d
open MeasureTheory Finset
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N k : ℕ} {a b C : ℝ} {F X Y : Ω → ℝ}

omit [IsProbabilityMeasure μ] in
theorem product_moment (ha : 0 < a) (hb : 0 < b) (hi : Integrable F μ)
    (hx : Integrable (fun ω ↦ (X ω)^2) μ) (hy : Integrable (fun ω ↦ (Y ω)^2) μ)
    (hf : ∀ ω, F ω ≤ X ω * Y ω)
    (hX : (∫ ω, (X ω)^2 ∂μ) ≤ C*a^2)
    (hY : (∫ ω, (Y ω)^2 ∂μ) ≤ C*b^2) :
    (∫ ω, F ω ∂μ) ≤ C*a*b := by
  have hp : 0 < 2*a*b := by positivity
  have hh : (∫ ω, (2*a*b) * F ω ∂μ) ≤
      ∫ ω, b^2 * (X ω)^2 + a^2 * (Y ω)^2 ∂μ := by
    apply integral_mono (hi.const_mul _) ((hx.const_mul _).add (hy.const_mul _))
    intro ω
    change 2*a*b*F ω ≤ b^2*(X ω)^2 + a^2*(Y ω)^2
    linarith only [mul_le_mul_of_nonneg_left (hf ω) hp.le,sq_nonneg (b*X ω-a*Y ω)]
  rw [integral_const_mul,integral_add (hx.const_mul _) (hy.const_mul _),
    integral_const_mul,integral_const_mul] at hh
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hh,mul_le_mul_of_nonneg_left hX (sq_nonneg b),
    mul_le_mul_of_nonneg_left hY (sq_nonneg a)]

theorem count_integrable {Z : Ω → ℕ} (μ : Measure Ω) [IsFiniteMeasure μ]
    (hb : ∀ ω, Z ω ≤ N) (hm : ∀ j, MeasurableSet {ω | j ≤ Z ω}) :
    Integrable (fun ω ↦ (Z ω:ℝ)) μ :=
  integrable_layers (φ := fun k ↦ (k:ℝ)) μ hb hm (by norm_num)

theorem one_le_countMean {Z : Ω → ℕ} (hz : ∀ ω, 0 < Z ω)
    (hi : Integrable (fun ω ↦ (Z ω:ℝ)) μ) : 1 ≤ countMean μ Z := by
  have hle : (fun _ : Ω ↦ (1:ℝ)) ≤ fun ω ↦ (Z ω:ℝ) :=
    fun ω ↦ by
      change (1:ℝ) ≤ (Z ω:ℝ)
      exact_mod_cast (show 1 ≤ Z ω from hz ω)
  simpa only [integral_const,probReal_univ,one_smul,countMean] using
    integral_mono (integrable_const _) hi hle

variable {I : Type} [Fintype I] [Nonempty I] {Z : I → Ω → ℕ}

theorem max_moment (hc : Fintype.card I ≤ 2^k) (ha : 1 ≤ a)
    (hb : ∀ i ω, Z i ω ≤ N) (hm : ∀ i j, MeasurableSet {ω | j ≤ Z i ω})
    (hg : ∀ i, Geometric μ (Z i) (tailWidth a)) :
    Integrable (fun ω ↦ ((univ.sup (fun i ↦ Z i ω):ℕ):ℝ)^2) μ ∧
    (∫ ω, ((univ.sup (fun i ↦ Z i ω):ℕ):ℝ)^2 ∂μ) ≤ 54*(((k:ℝ)+1)*a)^2 := by
  constructor
  · apply integrable_layers (φ := fun i ↦ (i:ℝ)^2) (N := N)
    · exact fun ω ↦ Finset.sup_le_iff.mpr (fun i _ ↦ hb i ω)
    · intro j
      rw [sup_event]
      exact MeasurableSet.iUnion (fun i ↦ hm i j)
    · norm_num
  · refine (sup_second hc (tailWidth_pos a) hb hm hg).trans ?_
    push_cast
    have hu := mul_le_mul_of_nonneg_left (tailWidth_bound ha)
      (by positivity : 0 ≤ (k:ℝ)+1)
    have hsq := pow_le_pow_left₀ (by positivity) hu 2
    linarith only [hsq]

#print axioms product_moment
#print axioms max_moment
end
end KiwiLean.P5d
