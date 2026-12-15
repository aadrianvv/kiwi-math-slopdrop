module

public import KiwiLean.R400.ThetaCusp
public import KiwiLean.R400.LambdaFiniteSymmetries

@[expose] public section

/-!
# Compact preimage representatives for the actual theta ratio

All six target changes preserve the punctured plane. On the standard
fundamental domain, the theta ratio tends uniformly to zero with height.
Hence a compact subset of the punctured plane cannot have reduced
preimages at arbitrarily large height. Undoing one of six fixed
representatives puts a deck translate in a single compact set.
-/

namespace KiwiLean.R400.LambdaCompactReduction

open Matrix.SpecialLinearGroup UpperHalfPlane Filter Set
open scoped MatrixGroups Topology
open JacobiProduct JacobiGoldberg StripAmplitude SampleD IntervalReplay
open ThetaLambdaLaw ThetaCusp LambdaFiniteSymmetries
noncomputable section

private local instance : ContinuousConstSMul SL(2, ℤ) ℍ where
  continuous_const_smul g := by
    change Continuous (fun z : ℍ => (Matrix.SpecialLinearGroup.mapGL ℝ g) • z)
    exact continuous_const_smul _

abbrev PuncturedPlane := {z : ℂ // z ≠ 0 ∧ z ≠ 1}

def lambdaMap (τ : ℍ) : PuncturedPlane :=
  ⟨upperLambda τ, upperLambda_punctures τ⟩

private theorem quarter_fourth (τ : ℂ) :
    ‖quarterPrefactor τ‖ ^ 4 = 16 * radius τ := by
  have value : ‖quarterPrefactor τ‖ = 2 * Real.exp (-(Real.pi / 4) * τ.im) := by
    unfold quarterPrefactor
    rw [norm_mul, Complex.norm_exp, Complex.norm_ofNat]
    congr 2
    simp [Complex.mul_re, Complex.mul_im]
  rw [value, mul_pow, ← Real.exp_nat_mul, radius]
  have exponent : (4 : ℝ) * (-(Real.pi / 4) * τ.im) = -Real.pi * τ.im := by ring
  norm_num only [Nat.cast_ofNat] 
  rw [exponent]

/-- Uniform cusp decay; no condition on the real part of τ. -/
theorem norm_upperLambda_le_radius (τ : ℍ) (small : radius (τ : ℂ) ≤ 1 / 5) :
    ‖upperLambda τ‖ ≤ 1296 * radius (τ : ℂ) := by
  let q := exactNome (τ : ℂ)
  have hq : ‖q‖ ≤ (1 : ℝ) / 5 := by simpa only [q, norm_nome] using small
  have hqlt : ‖q‖ < 1 := hq.trans_lt (by norm_num)
  have core (t : ℕ) : ‖powerSeries (thetaCoefficient t) q - 1‖ ≤ 1 / 2 := by
    apply (norm_core_sub_one_le t hqlt).trans
    apply (div_le_iff₀ (sub_pos.mpr hqlt)).2
    linarith
  have lower : (1 : ℝ) / 2 ≤ ‖powerSeries (thetaCoefficient 1) q‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (powerSeries (thetaCoefficient 1) q)
    rw [norm_one, norm_sub_rev] at h
    linarith [core 1]
  have upper : ‖powerSeries (thetaCoefficient 2) q‖ ≤ (3 : ℝ) / 2 := by
    have h := norm_sub_norm_le (powerSeries (thetaCoefficient 2) q) (1 : ℂ)
    rw [norm_one] at h
    linarith [core 2]
  have den : 0 < ‖powerSeries (thetaCoefficient 1) q‖ := (by norm_num : (0 : ℝ) < 1/2).trans_le lower
  have ratio : ‖powerSeries (thetaCoefficient 2) q‖ /
      ‖powerSeries (thetaCoefficient 1) q‖ ≤ (3 : ℝ) := by
    apply (div_le_iff₀ den).2
    linarith
  have ratioNonnegative : 0 ≤ ‖powerSeries (thetaCoefficient 2) q‖ /
      ‖powerSeries (thetaCoefficient 1) q‖ := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have explicit : ‖upperLambda τ‖ = ‖quarterPrefactor (τ : ℂ)‖ ^ 4 *
      (‖powerSeries (thetaCoefficient 2) q‖ / ‖powerSeries (thetaCoefficient 1) q‖) ^ 4 := by
    unfold upperLambda thetaLambda thetaSeries
    rw [norm_div, norm_pow, norm_pow, norm_mul, norm_mul, thetaPrefactor, thetaPrefactor]
    norm_num
    rw [mul_pow, div_pow, mul_div_assoc]
  rw [explicit, quarter_fourth]
  calc
    _ ≤ (16 * radius (τ : ℂ)) * (3 : ℝ)^4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ratioNonnegative ratio _) (by unfold radius; positivity)
    _ = _ := by ring

theorem eventually_small_at_height {d : ℝ} (hd : 0 < d) :
    ∃ Y : ℝ, ∀ τ : ℍ, Y ≤ τ.im → ‖upperLambda τ‖ < d := by
  have r : Tendsto (fun y : ℝ => Real.exp (-Real.pi * y)) atTop (𝓝 0) := by
    have g := tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop Real.pi_pos)
    simpa only [Function.comp_def, neg_mul, id_eq] using Real.tendsto_exp_atBot.comp g
  have small : ∀ᶠ y : ℝ in atTop, Real.exp (-Real.pi * y) < min (1 / 5) (d / 1296) :=
    (tendsto_order.mp r).2 _ (lt_min (by norm_num) (by positivity))
  obtain ⟨Y, hY⟩ := eventually_atTop.1 small
  refine ⟨Y, fun τ ge => ?_⟩
  have h : radius (τ : ℂ) < min (1 / 5) (d / 1296) := hY τ.im ge
  have hr : radius (τ : ℂ) < d / 1296 := h.trans_le (min_le_right _ _)
  apply (norm_upperLambda_le_radius τ (h.le.trans (min_le_left _ _))).trans_lt
  linarith

private theorem targetSym_continuousOn (i : Fin 6) :
    ContinuousOn (targetSym i) {z | z ≠ 0 ∧ z ≠ 1} := by
  fin_cases i
  · exact continuous_id.continuousOn
  · exact (continuous_const.sub continuous_id).continuousOn
  · exact continuous_id.continuousOn.div (continuous_id.sub continuous_const).continuousOn
      (fun z hz => sub_ne_zero.mpr hz.2)
  · exact (continuous_id.sub continuous_const).continuousOn.div continuous_id.continuousOn
      (fun z hz => hz.1)
  · exact continuous_const.continuousOn.div (continuous_const.sub continuous_id).continuousOn
      (fun z hz => sub_ne_zero.mpr (Ne.symm hz.2))
  · exact continuous_const.continuousOn.div continuous_id.continuousOn (fun z hz => hz.1)

private theorem targetSym_ne_zero (i : Fin 6) {z : ℂ} (hz : z ≠ 0) (h1 : z ≠ 1) :
    targetSym i z ≠ 0 := by
  have hn : z - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hn' : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  fin_cases i
  · exact hz
  · exact hn'
  · exact div_ne_zero hz hn
  · exact div_ne_zero hn hz
  · exact div_ne_zero one_ne_zero hn'
  · exact div_ne_zero one_ne_zero hz

private theorem orbit_away_from_zero {K : Set PuncturedPlane} (compactK : IsCompact K) :
    ∃ d : ℝ, 0 < d ∧ ∀ z ∈ K, ∀ i : Fin 6, d ≤ ‖targetSym i (z : ℂ)‖ := by
  classical
  let orbit : Set ℂ := ⋃ i : Fin 6, targetSym i '' (Subtype.val '' K)
  have compactOrbit : IsCompact orbit := by
    apply isCompact_iUnion
    intro i
    apply (compactK.image continuous_subtype_val).image_of_continuousOn
    refine (targetSym_continuousOn i).mono ?_
    rintro _ ⟨z, _, rfl⟩
    exact z.2
  have nonzero : (0 : ℂ) ∉ orbit := by
    intro zero
    obtain ⟨i, h⟩ := mem_iUnion.mp zero
    rcases h with ⟨_, ⟨z, _, rfl⟩, hz⟩
    exact targetSym_ne_zero i z.2.1 z.2.2 hz
  obtain ⟨d, hd, contained⟩ := Metric.isOpen_iff.mp compactOrbit.isClosed.isOpen_compl 0 nonzero
  refine ⟨d, hd, fun z hz i => ?_⟩
  have inOrbit : targetSym i (z : ℂ) ∈ orbit :=
    mem_iUnion.mpr ⟨i, mem_image_of_mem _ (mem_image_of_mem _ hz)⟩
  by_contra! lt
  have memBall : targetSym i (z : ℂ) ∈ Metric.ball 0 d := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt
  exact contained memBall inOrbit

/-- Every compact target set has a compact set meeting every deck orbit
above it, using only identities of the actual theta ratio. -/
theorem has_compact_deck_representatives (K : Set PuncturedPlane) (compactK : IsCompact K) :
    ∃ C : Set ℍ, IsCompact C ∧ ∀ τ : ℍ, lambdaMap τ ∈ K →
      ∃ h : ℍ ≃ₜ ℍ, (∀ z, lambdaMap (h z) = lambdaMap z) ∧ h τ ∈ C := by
  classical
  obtain ⟨d, hd, avoid⟩ := orbit_away_from_zero compactK
  obtain ⟨Y, small⟩ := eventually_small_at_height hd
  let F := ModularGroup.truncatedFundamentalDomain Y
  let C : Set ℍ := ⋃ i : Fin 6, (fun z : ℍ => (representative i)⁻¹ • z) '' F
  refine ⟨C, ?_, fun τ hτ => ?_⟩
  · apply isCompact_iUnion
    intro i
    exact (ModularGroup.isCompact_truncatedFundamentalDomain Y).image (continuous_const_smul _)
  · obtain ⟨γ, reduced⟩ := ModularGroup.exists_smul_mem_fd τ
    obtain ⟨i, action⟩ := exists_uniform_symmetry γ
    have height : (γ • τ).im ≤ Y := by
      by_contra! hhigh
      exact (not_lt_of_ge (by rw [action]; exact avoid (lambdaMap τ) hτ i)) (small (γ • τ) hhigh.le)
    let h : ℍ ≃ₜ ℍ := Homeomorph.smul ((representative i)⁻¹ * γ)
    refine ⟨h, fun z => Subtype.ext ?_, ?_⟩
    · change upperLambda (((representative i)⁻¹ * γ) • z) = upperLambda z
      rw [mul_smul]
      let w : ℍ := (representative i)⁻¹ • (γ • z)
      have stepped : representative i • w = γ • z := by unfold w; rw [smul_inv_smul]
      have both := representative_acts i w
      rw [stepped, action z] at both
      exact targetSym_injective i (upperLambda_punctures w) (upperLambda_punctures z) both.symm
    · apply mem_iUnion.mpr
      refine ⟨i, γ • τ, ⟨reduced, height⟩, ?_⟩
      exact (mul_smul ((representative i)⁻¹) γ τ).symm

end
end KiwiLean.R400.LambdaCompactReduction
