import KiwiLean.R191.WeightedBoundary
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! R191 §1: the weighted Laplace estimate on compact sets.
Rather than assume global square integrability, test against the transform
itself on each compact set, then exhaust the space by closed balls. -/

noncomputable section

open MeasureTheory Set Filter Module Complex Metric
open scoped Topology RealInnerProductSpace Real ComplexConjugate

namespace KiwiLean.R191

section Compact

variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    {A : Set X} {μ : Measure X} {c : X → ℝ} {a : X → ℂ}

/-- Differentiation under the integral for a continuous real phase on a compact domain.
The multiplier need only be integrable, not continuous. -/
theorem entire_compact_transform (hA : IsCompact A) (hc : Continuous c)
    (ha : IntegrableOn a A μ) :
    Differentiable ℂ (fun z : ℂ => ∫ x in A, Complex.exp (z * c x) * a x ∂μ) := by
  intro z
  let D (w : ℂ) (x : X) := Complex.exp (w * c x) * (c x : ℂ)
  have hcD : Continuous (fun p : ℂ × X => D p.1 p.2) := by unfold D; fun_prop
  obtain ⟨C, hC⟩ := ((isCompact_closedBall z 1).prod hA).exists_bound_of_continuousOn
    hcD.continuousOn
  have hint (w : ℂ) : IntegrableOn (fun x => Complex.exp (w * c x) * a x) A μ :=
    IntegrableOn.continuousOn_mul (by fun_prop) ha hA
  have hD : IntegrableOn (fun x => D z x * a x) A μ :=
    IntegrableOn.continuousOn_mul (by unfold D; fun_prop) ha hA
  have hd : ∀ᵐ x ∂μ.restrict A, ∀ w ∈ closedBall z 1,
      HasDerivAt (fun v => Complex.exp (v * c x) * a x) (D w x * a x) w := by
    refine Eventually.of_forall fun x w _ => ?_
    simpa [D] using (((hasDerivAt_id' w).mul_const (c x : ℂ)).cexp.mul_const (a x))
  have hb : ∀ᵐ x ∂μ.restrict A, ∀ w ∈ closedBall z 1, ‖D w x * a x‖ ≤ C * ‖a x‖ := by
    filter_upwards [ae_restrict_mem hA.measurableSet] with x hx
    intro w hw
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC (w, x) ⟨hw, hx⟩) (norm_nonneg _)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w x => Complex.exp (w * c x) * a x) (F' := fun w x => D w x * a x)
    (closedBall_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun w => (hint w).aestronglyMeasurable)
    (hint z) hD.aestronglyMeasurable hb (ha.norm.const_mul C) hd).2.differentiableAt

/-- A nonpositive phase gives a uniform bound on the right half-plane. -/
theorem norm_compact_transform_le (hA : IsCompact A) (ha : IntegrableOn a A μ)
    (hc : ∀ x ∈ A, c x ≤ 0) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖∫ x in A, Complex.exp (z * c x) * a x ∂μ‖ ≤ ∫ x in A, ‖a x‖ ∂μ := by
  apply norm_integral_le_of_norm_le ha.norm
  filter_upwards [ae_restrict_mem hA.measurableSet] with x hx
  rw [norm_mul, Complex.norm_exp]
  apply mul_le_of_le_one_left (norm_nonneg _)
  rw [Real.exp_le_one_iff, Complex.mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact mul_nonpos_of_nonneg_of_nonpos hz (hc x hx)

end Compact

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} {h : E → ℝ} {f : E → ℂ}

/-- Transfer the sharp boundary estimate to parameter 1 by the weighted
half-plane lemma. Fubini joins the holomorphic and Fourier representations. -/
theorem weightedLaplace_pair_sq {B : Set E} {g : E → ℂ}
    (hd : 0 < finrank ℝ E) (hB : IsCompact B) (hK : IsCompact K) (hh : Continuous h)
    (hs : ∀ x ∈ K, ∀ ξ, ⟪x, ξ⟫ ≤ h ξ)
    (hf : MemLp f 2 (volume.restrict K)) (hg : MemLp g 2 (volume.restrict B)) :
    ‖∫ ξ in B, weightedLaplace K h f 1 ξ * conj (g ξ)‖ ^ 2 ≤
      ((2 * π) ^ finrank ℝ E * ∫ x in K, ‖f x‖ ^ 2) * ∫ ξ in B, ‖g ξ‖ ^ 2 := by
  have : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr hB.measure_lt_top.ne
  let c (p : E × E) := ⟪p.1, p.2⟫ - h p.2
  let a (p : E × E) := f p.1 * conj (g p.2)
  let μ : Measure (E × E) := (volume : Measure E).prod volume
  let F (z : ℂ) := ∫ p in K ×ˢ B, Complex.exp (z * c p) * a p ∂μ
  have hc : Continuous c := by unfold c; fun_prop
  have hneg : ∀ p ∈ K ×ˢ B, c p ≤ 0 :=
    fun p hp => sub_nonpos.mpr (hs p.1 hp.1 p.2)
  have ha : IntegrableOn a (K ×ˢ B) μ := by
    rw [IntegrableOn, show μ = (volume : Measure E).prod volume from rfl, ← Measure.prod_restrict]
    exact (hf.integrable (by norm_num)).mul_prod (hg.star.integrable (by norm_num))
  have hF (z : ℂ) : F z = ∫ ξ in B, weightedLaplace K h f z ξ * conj (g ξ) := by
    have hi : IntegrableOn (fun p => Complex.exp (z * c p) * a p) (K ×ˢ B) μ :=
      IntegrableOn.continuousOn_mul (by fun_prop) ha (hK.prod hB)
    unfold F μ
    unfold IntegrableOn μ at hi
    rw [← Measure.prod_restrict] at hi ⊢
    rw [integral_prod_symm _ hi]
    apply integral_congr_ae
    filter_upwards with ξ
    simp only [c, a, weightedLaplace, ← mul_assoc, integral_mul_const]
  rw [← hF]
  refine Kiwi.R191.halfPlane_weighted (finrank ℝ E)
    (entire_compact_transform (hK.prod hB) hc ha)
    (fun z hz => norm_compact_transform_le (hK.prod hB) ha hneg hz) ?_
  intro u
  rw [hF]
  exact weightedLaplace_boundary_pair hd hB hK hh hs hf hg u

theorem weightedLaplace_compact_sq {B : Set E}
    (hd : 0 < finrank ℝ E) (hB : IsCompact B) (hK : IsCompact K) (hh : Continuous h)
    (hs : ∀ x ∈ K, ∀ ξ, ⟪x, ξ⟫ ≤ h ξ)
    (hf : MemLp f 2 (volume.restrict K)) :
    (∫ ξ in B, ‖weightedLaplace K h f 1 ξ‖ ^ 2) ≤
      (2 * π) ^ finrank ℝ E * ∫ x in K, ‖f x‖ ^ 2 := by
  let L := weightedLaplace K h f 1
  have hL : MemLp L 2 (volume.restrict B) :=
    memLpOn_weightedLaplace hB hK hh hs hf (by simp)
  have bound := weightedLaplace_pair_sq hd hB hK hh hs hf hL
  have hpair : (∫ ξ in B, L ξ * conj (L ξ)) = ((∫ ξ in B, ‖L ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [Complex.mul_conj', Complex.ofReal_pow]
  have hnonneg : 0 ≤ ∫ ξ in B, ‖L ξ‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  change ‖∫ ξ in B, L ξ * conj (L ξ)‖ ^ 2 ≤ _ at bound
  rw [hpair, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnonneg, sq] at bound
  rcases hnonneg.eq_or_lt with he | hp
  · change (∫ ξ in B, ‖L ξ‖ ^ 2) ≤ _
    rw [← he]
    positivity
  exact (mul_le_mul_iff_left₀ hp).mp bound

/-- R191, equation (3), squared. No a priori integrability of the transform
on the full frequency space is assumed. The proof works with any continuous
upper bound on the support function. -/
theorem weightedLaplace_sq (hd : 0 < finrank ℝ E) (hK : IsCompact K)
    (hh : Continuous h) (hs : ∀ x ∈ K, ∀ ξ, ⟪x, ξ⟫ ≤ h ξ)
    (hf : MemLp f 2 (volume.restrict K)) :
    MemLp (weightedLaplace K h f 1) 2 ∧
    (∫ ξ, ‖weightedLaplace K h f 1 ξ‖ ^ 2) ≤
      (2 * π) ^ finrank ℝ E * ∫ x in K, ‖f x‖ ^ 2 := by
  have hc := continuous_weightedLaplace hK hh hs hf (z := 1) (by simp)
  have cover : AECover (volume : Measure E) atTop (fun n : ℕ => closedBall 0 (n : ℝ)) :=
    aecover_closedBall tendsto_natCast_atTop_atTop
  have bounds : ∀ᶠ n : ℕ in atTop, (∫ ξ in closedBall 0 (n : ℝ), ‖weightedLaplace K h f 1 ξ‖ ^ 2) ≤
      (2 * π) ^ finrank ℝ E * ∫ x in K, ‖f x‖ ^ 2 :=
    Eventually.of_forall fun _ => weightedLaplace_compact_sq hd (isCompact_closedBall _ _) hK hh hs hf
  have hint : Integrable (fun ξ => ‖weightedLaplace K h f 1 ξ‖ ^ 2) :=
    cover.integrable_of_integral_bounded_of_nonneg_ae _
      (fun _ => (hc.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (Eventually.of_forall fun _ => sq_nonneg _) bounds
  exact ⟨(memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).mpr hint,
    le_of_tendsto (cover.integral_tendsto_of_countably_generated hint) bounds⟩

/-- Real version for the kernel comparison of R191 §2. -/
theorem weightedLaplace_real_sq {f : E → ℝ} (hd : 0 < finrank ℝ E) (hK : IsCompact K)
    (hh : Continuous h) (hs : ∀ x ∈ K, ∀ ξ, ⟪x, ξ⟫ ≤ h ξ)
    (hf : MemLp f 2 (volume.restrict K)) :
    MemLp (fun ξ => ∫ x in K, Real.exp (⟪x, ξ⟫ - h ξ) * f x) 2 ∧
    (∫ ξ, (∫ x in K, Real.exp (⟪x, ξ⟫ - h ξ) * f x) ^ 2) ≤
      (2 * π) ^ finrank ℝ E * ∫ x in K, f x ^ 2 := by
  let L (ξ : E) := ∫ x in K, Real.exp (⟪x, ξ⟫ - h ξ) * f x
  have eq : weightedLaplace K h (fun x => (f x : ℂ)) 1 = fun ξ => (L ξ : ℂ) := by
    funext ξ
    unfold L weightedLaplace
    rw [← integral_complex_ofReal]
    simp only [one_mul, Complex.ofReal_mul, Complex.ofReal_exp]
  obtain ⟨hm, hb⟩ := weightedLaplace_sq hd hK hh hs (f := fun x => (f x : ℂ)) hf.ofReal
  rw [eq] at hm hb
  refine ⟨?_, ?_⟩
  · simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hm.re
  · simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hb

#print axioms weightedLaplace_pair_sq
#print axioms weightedLaplace_sq
end KiwiLean.R191
