import KiwiLean.R403RieszBasis
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-!
# R403: uniform separation of the actual basis frequencies

Continuity of the characteristic function at zero and the bounded inverse
of synthesis suffice, even for an arbitrary finite Borel measure. No
smoothness or boundedness of its support is required.
-/

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal lp ComplexInnerProductSpace ComplexConjugate Classical
noncomputable section
namespace KiwiLean.R403

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E}
    {t : ι → E} {S : ℓ²(ι, ℂ) ≃L[ℂ] Lp ℂ 2 μ}

lemma Synthesizes.gram (hS : Synthesizes S.toContinuousLinearMap t) (i j : ι) :
    ⟪S (impulse i), S (impulse j)⟫ = charFun μ (t j - t i) := by
  rw [L2.inner_def, charFun_apply]
  apply integral_congr_ae
  filter_upwards [hS i, hS j] with x hi hj
  change S (impulse i) x = _ at hi
  change S (impulse j) x = _ at hj
  rw [hi, hj, RCLike.inner_apply]
  simp only [rieszWave, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_add, inner_sub_right, Complex.ofReal_sub, sub_mul, mul_neg,
    ← sub_eq_add_neg, real_inner_comm x]

lemma impulse_dist (i j : ι) (h : i ≠ j) : 1 ≤ dist (impulse i) (impulse j) := by
  have he := lp.norm_apply_le_norm (by simp : (2 : ℝ≥0∞) ≠ 0) (impulse i - impulse j) i
  rw [dist_eq_norm]
  simpa only [lp.coeFn_sub, Pi.sub_apply, impulse, lp.single_apply_ne _ _ _ h,
    lp.single_apply_self, sub_zero, norm_one] using he

variable [BorelSpace E] [SecondCountableTopology E] [IsFiniteMeasure μ]

/-- Every pair of distinct indices is separated by the same radius. -/
theorem Synthesizes.separated (hS : Synthesizes S.toContinuousLinearMap t) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j, i ≠ j → r ≤ dist (t i) (t j) := by
  let c : ℝ := ‖S.symm.toContinuousLinearMap‖₊
  let g (y : E) := c ^ 2 * (2 * RCLike.re (charFun μ 0) - 2 * RCLike.re (charFun μ y))
  have hg : Continuous g := by
    exact continuous_const.mul (continuous_const.sub (continuous_const.mul
      (RCLike.continuous_re.comp continuous_charFun)))
  have he : g 0 < 1 := by simp [g]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
    (hg.continuousAt.eventually (gt_mem_nhds he))
  refine ⟨r, hr, fun i j hij ↦ ?_⟩
  by_contra! hnear
  have hz : g (t j - t i) < 1 :=
    hball (by rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm]; exact hnear)
  have hlo : 1 ≤ c * dist (S (impulse i)) (S (impulse j)) :=
    (impulse_dist i j hij).trans (S.antilipschitzWith.le_mul_dist _ _)
  have hb := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlo 2
  rw [one_pow, mul_pow, dist_eq_norm, norm_sub_sq (𝕜 := ℂ),
    ← inner_self_eq_norm_sq (𝕜 := ℂ) (S (impulse i)),
    ← inner_self_eq_norm_sq (𝕜 := ℂ) (S (impulse j)),
    hS.gram, hS.gram, hS.gram, sub_self, sub_self] at hb
  unfold g at hz
  linarith

/-- A direct consequence of the exponential basis hypothesis.
The witness includes the full synthesis isomorphism, not just separation. -/
theorem HasExponentialBasis.separated (hb : HasExponentialBasis μ) :
    ∃ (Λ : Set E) (S : ℓ²(Λ, ℂ) ≃L[ℂ] Lp ℂ 2 μ) (r : ℝ),
      Λ.Countable ∧ Synthesizes S.toContinuousLinearMap Subtype.val ∧
      0 < r ∧ ∀ a ∈ Λ, ∀ b ∈ Λ, a ≠ b → r ≤ dist a b := by
  obtain ⟨Λ, hΛ, S, hs⟩ := hb
  have h : Synthesizes S.toContinuousLinearMap Subtype.val := hs
  obtain ⟨r, hr, hd⟩ := h.separated
  exact ⟨Λ, S, r, hΛ, h, hr, fun a ha b hb hne ↦
    hd ⟨a, ha⟩ ⟨b, hb⟩ (fun he ↦ hne (congrArg Subtype.val he))⟩

#print axioms Synthesizes.gram
#print axioms Synthesizes.separated
#print axioms HasExponentialBasis.separated

end KiwiLean.R403
