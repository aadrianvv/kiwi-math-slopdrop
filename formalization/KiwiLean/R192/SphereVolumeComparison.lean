import KiwiLean.R192.AtomicSphereVolume
import KiwiLean.R192.CanonicalStableMixedBound
import KiwiLean.R192.HalfMomentRatio
import KiwiLean.R192.PrintedVolumeBenchmark
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# R192 §5: the exact dimension-n sphere-volume comparison

The approximants are one sequence of finite Borel direction maps.
Their closed bodies and polars converge in volume, while their stable
matrix laws are read from the original common cloud. The lower bound
passes through the literal determinant half ratio, not a product of
separately limited expectations.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped ENNReal Topology

namespace KiwiLean.R192.SphereVolumeComparison

open GaussianLaplaceMixture StablePrimalVolume SphereGaugeApproximation SphereVolumeLimit
open StableAnchorWitness StableMatrixPositive CommonCloudFatou CommonCloudVolumeHandoff
open AtomicStableMatrixLaw AtomicSphereVolume CanonicalStableMixedBound HalfMomentRatio
open OppositeMomentTonelli PrintedVolumeBenchmark CoordinateBallVolume

noncomputable section

variable {n : ℕ} [Nonempty (Fin n)]

/-- The exact Eq. (10) factor times the canonical stable half ratio
is a lower bound for the original directional volume product. -/
theorem sphereVolumeProduct_ge_canonicalHalfRatio (ν : Measure (Directions n)) [IsFiniteMeasure ν]
    {p : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    (span : Submodule.span ℝ (Subtype.val '' ν.support) = ⊤) :
    ENNReal.ofReal (eq10VolumeFactor n p) * canonicalHalfRatio ν (p / 2) ≤
      sphereVolumeProduct ν p := by
  classical
  have hp₀ : 0 < p := zero_lt_one.trans hp
  obtain ⟨δ, dpos, coercive⟩ := exists_sphereGauge_lower ν hp₀ span
  let e (j : ℕ) : ℝ := 1 / ((j : ℝ) + 2)
  have ep (j : ℕ) : 0 < e j := by dsimp [e]; positivity
  have elt (j : ℕ) : e j < 1 := by
    unfold e
    rw [div_lt_iff₀ (by positivity), one_mul]
    have jnn : 0 ≤ (j : ℝ) := by positivity
    linarith
  have et : Tendsto e atTop (𝓝 0) := by
    have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
    change Tendsto (fun j : ℕ => (1 : ℝ) / ((j + 2 : ℕ) : ℝ)) atTop (𝓝 0) at h
    simpa only [e, Nat.cast_add, Nat.cast_ofNat] using h
  have step (j : ℕ) := exists_atomic_gauge_approximation ν hp₀ (mul_pos (ep j) dpos) (ep j)
  choose move centers measurableMove close positiveMass decompose err using step
  have converge (u : Directions n) : Tendsto (fun j => move j u) atTop (𝓝 u) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun j => by rw [dist_comm]; exact (close j u).le) et
  let V (j : ℕ) := sphereVolumeProduct (ν.map (move j)) p
  have volumeLimit := sphereVolumeProduct_tendsto ν (fun j => ν.map (move j)) hp₀ dpos
    coercive e (fun j => (ep j).le) elt et err
  have hα : 0 < p / 2 := half_pos hp₀
  have hα₁ : p / 2 < 1 := by linarith
  have heq : 2 * (p / 2) = p := by ring
  have finite (j : ℕ) :
      V j = ENNReal.ofReal (eq10VolumeFactor n p) * canonicalHalfRatio (ν.map (move j)) (p / 2) := by
    let atom (i : centers j) := i.val
    let w (i : centers j) := (ν.map (move j)) {i.val}
    have eqAtoms : ν.map (move j) = directionAtoms atom w := by
      apply (decompose j).trans
      unfold directionAtoms
      rw [Finset.univ_eq_attach]
      exact (Finset.sum_attach (centers j) (fun u => (ν.map (move j)) {u} • Measure.dirac u)).symm
    have wp (i : centers j) : 0 < w i := (positiveMass j i.val i.property).1
    have wf (i : centers j) : w i ≠ ∞ := (positiveMass j i.val i.property).2.ne
    have gaugePos (x : Euclidean n) (hx : x ≠ 0) :
        0 < directionGauge (ν.map (move j)) (2 * (p / 2)) x := by
      rw [heq]
      have positive : 0 < directionGauge ν p x :=
        (mul_pos dpos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) _)).trans_le (coercive x)
      have h1 := (abs_le.mp (err j x)).1
      have h2 := mul_le_mul_of_nonneg_left (coercive x) (ep j).le
      rw [← mul_assoc] at h2
      have h3 : 0 < (1 - e j) * directionGauge ν p x :=
        mul_pos (sub_pos.mpr (elt j)) positive
      nlinarith
    have eq := sphereVolumeProduct_finite_eq10 (ν.map (move j)) hα hα₁
      (heq.symm ▸ hp) atom w wp wf eqAtoms gaugePos
    simpa only [heq, V] using eq
  exact canonical_eq10_limit ν hp hp₂ span move measurableMove converge V
    (sphereVolumeProduct ν p) volumeLimit (Filter.Eventually.of_forall finite)

/-- The two canonical half moments are the same nonnegative ratio
used in the geometric limit. -/
theorem canonicalHalfRatio_eq_opposite_moments (ν : Measure (Directions n)) [IsFiniteMeasure ν]
    {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (span : Submodule.span ℝ (Subtype.val '' ν.support) = ⊤) :
    let P := canonicalPairLaw ν α Subtype.val
    canonicalHalfRatio ν α =
      (∫⁻ z, ENNReal.ofReal ((firstMatrix z).det ^ (1 / 2 : ℝ)) ∂P) *
      (∫⁻ z, ENNReal.ofReal ((firstMatrix z).det ^ (-(1 / 2 : ℝ))) ∂P) := by
  let μ := canonicalLaw ν α (Subtype.val : Directions n → Fin n → ℝ)
  let P := canonicalPairLaw ν α (Subtype.val : Directions n → Fin n → ℝ)
  have dc (i : Fin n) : Continuous (fun u : Directions n => u.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have _ : IsProbabilityMeasure μ := canonicalLaw_probability ν α Subtype.val (fun i => (dc i).measurable)
  have mf : Measurable (Matrix.of : Entries n → Mat n) := Matrix.measurable_of _ _ _
  have indep : IndepFun (firstMatrix (n := n)) secondMatrix P := indepFun_prod mf mf
  have hf : MeasurePreserving (Prod.fst : Entries n × Entries n → Entries n) (μ.prod μ) μ :=
    measurePreserving_fst
  have hs : MeasurePreserving (Prod.snd : Entries n × Entries n → Entries n) (μ.prod μ) μ :=
    measurePreserving_snd
  have same : IdentDistrib (firstMatrix (n := n)) secondMatrix P P := by
    refine ⟨measurable_firstMatrix.aemeasurable, measurable_secondMatrix.aemeasurable, ?_⟩
    change Measure.map (Matrix.of ∘ Prod.fst) (μ.prod μ) =
      Measure.map (Matrix.of ∘ Prod.snd) (μ.prod μ)
    rw [← Measure.map_map mf hf.measurable, ← Measure.map_map mf hs.measurable, hf.map_eq, hs.map_eq]
  have pd1 := firstMatrix_posDef ν hα hα₁ Subtype.val dc unitDirection_bounded span
  have pd2 := secondMatrix_posDef ν hα hα₁ Subtype.val dc unitDirection_bounded span
  unfold canonicalHalfRatio
  exact (halfMoment_ratio pd1 pd2).trans (opposite_sample_expectation_eq_product
    measurable_firstMatrix measurable_secondMatrix pd1 indep same (1 / 2))

/-- The sharp lower bound in the actual spherical representation,
with the literal closed coordinate-ball benchmark. -/
theorem sphereVolumeProduct_ge_coordinate (ν : Measure (Directions n)) [IsFiniteMeasure ν]
    {p : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    (span : Submodule.span ℝ (Subtype.val '' ν.support) = ⊤) :
    volume (coordinateUnitBall n p) * volume (coordinateUnitBall n (p / (p - 1))) ≤
      sphereVolumeProduct ν p := by
  let α := p / 2
  have hβ : 1 / 2 < α := by dsimp [α]; linarith
  have hα : 0 < α := by linarith
  have hα₁ : α < 1 := by dsimp [α]; linarith
  have eqp : 2 * α = p := by dsimp [α]; ring
  have dc (i : Fin n) : Continuous (fun u : Directions n => u.val i) :=
    (continuous_apply i).comp continuous_subtype_val
  have lower := canonical_opposite_moment_bound ν (by norm_num : (0 : ℝ) < 1 / 2)
    hβ hα₁ Subtype.val dc unitDirection_bounded span
  have moments : ENNReal.ofReal (halfMomentConstant n α) ≤ canonicalHalfRatio ν α := by
    rw [canonicalHalfRatio_eq_opposite_moments ν hα hα₁ span]
    exact lower
  have bench := coordinate_comparison_of_half_moment n hβ moments
  rw [eqp] at bench
  rw [coordinate_unitBall_product hp]
  exact bench.trans (sphereVolumeProduct_ge_canonicalHalfRatio ν hp hp₂ span)

/-- A strictly larger half moment forces a strictly larger volume
product without running another approximation or assuming equality
survives a limit. -/
theorem sphereVolumeProduct_gt_coordinate_of_halfMoment
    (ν : Measure (Directions n)) [IsFiniteMeasure ν] {p : ℝ}
    (hp : 1 < p) (hp₂ : p < 2) (span : Submodule.span ℝ (Subtype.val '' ν.support) = ⊤)
    (strict : ENNReal.ofReal (halfMomentConstant n (p / 2)) < canonicalHalfRatio ν (p / 2)) :
    volume (coordinateUnitBall n p) * volume (coordinateUnitBall n (p / (p - 1))) <
      sphereVolumeProduct ν p := by
  have hβ : 1 / 2 < p / 2 := by linarith
  have bench := coordinate_strict_of_half_moment n hβ strict
  rw [show 2 * (p/2) = p by ring] at bench
  rw [coordinate_unitBall_product hp]
  exact bench.trans_le (sphereVolumeProduct_ge_canonicalHalfRatio ν hp hp₂ span)

end
end KiwiLean.R192.SphereVolumeComparison
