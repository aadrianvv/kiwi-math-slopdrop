import KiwiLean.S0003.NewtonPairGain
import KiwiLean.S0003.NewtonScale

/-! A uniform capacity gain for two Euclidean balls. We normalize
the Newton kernel as |x−y|^(2−d), so the coefficient of a single
ball in the dimensional capacity is factored out. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open scoped RealInnerProductSpace
namespace Newton
open Arrangement
open scoped ENNReal

variable {d : ℕ}

def capacity (S : Set (Space d)) :=
  ⨆ (μ : Measure (Space d)) (_ : IsProbabilityMeasure μ)
    (_ : ∀ᵐ w ∂μ, w ∈ S), 1 / energy μ

lemma capacity_test {S : Set (Space d)} (μ : Measure (Space d))
    (p : IsProbabilityMeasure μ) (e : ∀ᵐ w ∂μ, w ∈ S)
    {A : ℝ} (h : ENNReal.ofReal A * energy μ ≤ 1) :
    ENNReal.ofReal A ≤ capacity S := by
  refine le_iSup_of_le μ (le_iSup_of_le p (le_iSup_of_le e ?_))
  exact (ENNReal.le_div_iff_mul_le (Or.inr one_ne_zero) (Or.inr ENNReal.one_ne_top)).mpr h

lemma energy_to_capacity {a r : ℝ} (an : 0 ≤ a) (rn : 0 ≤ r)
    {E : ℝ≥0∞} (u : ENNReal.ofReal r * E ≤ ENNReal.ofReal (1-a)) :
    ENNReal.ofReal (r*(1+a)) * E ≤ 1 := by
  rw [ENNReal.ofReal_mul rn,mul_comm (ENNReal.ofReal r),mul_assoc]
  refine (mul_le_mul_right u _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_one.mpr (by nlinarith [sq_nonneg a])

theorem two_ball_test (hd : 3 ≤ d) :
    ∃ c ∈ Ioc (0:ℝ) (1/8), ∀ (x y : Space d) (r : ℝ), 0 < r →
      ∃ μ : Measure (Space d), IsProbabilityMeasure μ ∧
        (∀ᵐ w ∂μ, w ∈ Metric.closedBall x r ∪ Metric.closedBall y r) ∧
        ENNReal.ofReal (r^(d-2) * (1+c*min (dist x y/r) 1)) * energy μ ≤ 1 := by
  let _ : NeZero d := ⟨by omega⟩
  obtain ⟨c,⟨p,h⟩,G⟩ := pair_energy_gain hd
  refine ⟨c,⟨p,h⟩,?_⟩
  intro x y r rp
  let μ := pairLaw (r⁻¹ • x) (r⁻¹ • y)
  have m : Measurable (fun z : Space d => r • z) :=
    by fun_prop
  refine ⟨μ.map (fun z => r • z),
    (Measure.isProbabilityMeasure_map_iff m.aemeasurable).mpr inferInstance,
    scaled_inside rp x y,?_⟩
  have P : 0 ≤ min (dist x y/r) 1 := le_min (by positivity) zero_le_one
  refine energy_to_capacity (mul_nonneg p.le P) (by positivity) ?_
  rw [scale_energy hd rp]
  simpa only [dist_scale rp,μ] using G (r⁻¹ • x) (r⁻¹ • y)

theorem two_ball_capacity (hd : 3 ≤ d) :
    ∃ c ∈ Ioc (0:ℝ) (1/8), ∀ (x y : Space d) (r : ℝ), 0 < r →
      ENNReal.ofReal (r^(d-2) * (1+c*min (dist x y/r) 1)) ≤
        capacity (Metric.closedBall x r ∪ Metric.closedBall y r) := by
  obtain ⟨c,h,H⟩ := two_ball_test hd
  refine ⟨c,h,?_⟩
  intro x y r rp
  obtain ⟨μ,p,e,u⟩ := H x y r rp
  exact capacity_test μ p e u

end Newton
end KiwiLean.S0003
