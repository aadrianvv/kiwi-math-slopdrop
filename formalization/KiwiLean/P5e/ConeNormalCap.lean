import KiwiLean.P5e.ConeConvolution
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Real.Pi.Bounds

/-! A free standard Gaussian on Euclidean space is bounded by Lebesgue
measure. This elementary domination, not a local limit law, is enough
for the last-half-step density bound in the cone argument. -/
namespace KiwiLean.P5e.Cone
open MeasureTheory ProbabilityTheory Set Real Module WithLp
open scoped ENNReal
noncomputable section

theorem standard_le : gaussianReal 0 1 ≤ volume := by
  intro s
  rw [gaussianReal_apply _ one_ne_zero]
  have hi : (√(2*π))⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_sqrt.mpr (by linarith only [pi_gt_three]))
  refine le_trans (b := ∫⁻ _ in s, (1:ℝ≥0∞)) (lintegral_mono fun x ↦ ?_) (by simp)
  refine (ENNReal.ofReal_le_ofReal (show gaussianPDFReal 0 1 x ≤ 1 from ?_)).trans_eq
    ENNReal.ofReal_one
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  exact (mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))).trans hi

theorem prod_standard_le (ι : Type*) [Fintype ι] :
    Measure.pi (fun _ : ι ↦ gaussianReal 0 1) ≤ (volume : Measure (ι → ℝ)) := by
  let ρ := Measure.pi (fun _ : ι ↦ gaussianReal 0 1)
  have he : ρ.toOuterMeasure ≤ OuterMeasure.pi
      (fun _ : ι ↦ (volume : Measure ℝ).toOuterMeasure) := by
    refine OuterMeasure.le_pi.mpr (fun s _ ↦ ?_)
    change Measure.pi (fun _ : ι ↦ gaussianReal 0 1) (Set.pi univ s) ≤
      ∏ i, (volume : Measure ℝ) (s i)
    rw [Measure.pi_pi]
    exact Finset.prod_le_prod fun i _ ↦ standard_le (s i)
  intro s
  change ρ s ≤ Measure.pi (fun _ : ι ↦ (volume : Measure ℝ)) s
  rw [Measure.pi]
  exact (he s).trans (le_toMeasure_apply _ _ _)

theorem standard_density (ι : Type*) [Fintype ι] :
    stdGaussian (EuclideanSpace ℝ ι) ≤ volume := by
  rw [← map_pi_eq_stdGaussian,← (PiLp.volume_preserving_toLp ι).map_eq]
  exact Measure.map_mono (prod_standard_le ι) (PiLp.volume_preserving_toLp ι).measurable

theorem last_density (ι : Type*) [Fintype ι] :
    ∃ C > (0:ℝ), ∀ A : Set (EuclideanSpace ℝ ι), MeasurableSet A → volume A ≠ ∞ →
      ∀ x : EuclideanSpace ℝ ι,
        (stdGaussian (EuclideanSpace ℝ ι)).real {y | blend (x,y) ∈ A} ≤ C*volume.real A := by
  let r : ℝ := (√2)⁻¹
  have hr : r ≠ 0 := by unfold r; positivity
  let c := |(r ^ finrank ℝ (EuclideanSpace ℝ ι))⁻¹|
  have hc : 0 < c := abs_pos.mpr (inv_ne_zero (pow_ne_zero _ hr))
  refine ⟨c,hc,fun A _ hf x ↦ ?_⟩
  have he : volume {y | blend (x,y) ∈ A} = ENNReal.ofReal c * volume A := by
    change volume ((x+·) ⁻¹' ((r • ·) ⁻¹' A)) = _
    rw [measure_preimage_add,Measure.addHaar_preimage_smul volume hr]
  have hh := (standard_density ι _).trans_eq he
  exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hh).trans_eq
    (by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le]; rfl)

#print axioms standard_density
#print axioms last_density
end
end KiwiLean.P5e.Cone
