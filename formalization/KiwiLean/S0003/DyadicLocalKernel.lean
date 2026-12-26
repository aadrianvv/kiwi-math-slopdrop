import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! Dyadic integration of the Newtonian-type local singularity against
a measure with a polynomial small-ball upper bound. The exact geometric
series estimate is separated from any heat-kernel construction. -/
namespace KiwiLean.S0003
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def dyadicAnnulus (x : X) (R : ℝ) (j : ℕ) :=
  {z | R/(2:ℝ)^(j+1) ≤ dist z x ∧ dist z x ≤ R/(2:ℝ)^j}

theorem dyadicAnnulus_measurable (x : X) (R : ℝ) (j : ℕ) :
    MeasurableSet (dyadicAnnulus x R j) := by
  have hd : Measurable (fun z : X => dist z x) := (continuous_id.dist continuous_const).measurable
  exact (measurableSet_le measurable_const hd).inter (measurableSet_le hd measurable_const)

omit [MeasurableSpace X] [BorelSpace X] in
theorem punctured_ball_dyadic (x : X) (R : ℝ) (hR : 0 < R) :
    {z | 0 < dist z x ∧ dist z x ≤ R} ⊆ ⋃ j, dyadicAnnulus x R j := by
  intro z hz
  have hp : 0 < dist z x := hz.1
  have hex : ∃ j : ℕ, R/(2:ℝ)^(j+1) ≤ dist z x := by
    have H := (tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))) (R/dist z x)
    obtain ⟨j,hj⟩ := H.exists
    refine ⟨j,?_⟩
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)^(j+1))).mpr
    have h := (div_le_iff₀ hp).mp hj
    rw [pow_succ]
    nlinarith [mul_nonneg hp.le (show 0 ≤ (2:ℝ)^j by positivity)]
  let j := Nat.find hex
  refine mem_iUnion.mpr ⟨j,Nat.find_spec hex,?_⟩
  by_cases hj : j=0
  · rw [hj,pow_zero,div_one]
    exact hz.2
  have hj' : j-1 < j := by omega
  have hh := Nat.find_min hex hj'
  have hj1 : j-1+1=j := by omega
  rw [hj1] at hh
  exact le_of_not_ge hh

theorem dyadic_singular_lintegral (μ : Measure X) (x : X) (R C : ℝ)
    (hR : 0 < R) (_hC : 0 ≤ C) (d p : ℕ)
    (growth : ∀ r : ℝ, 0 < r → r ≤ R →
      μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C*r^d)) :
    ∫⁻ z in {z | 0 < dist z x ∧ dist z x ≤ R},
      ENNReal.ofReal (1/(dist z x)^p) ∂μ ≤
      ∑' j : ℕ, ENNReal.ofReal (((2:ℝ)^(j+1)/R)^p * (C*(R/(2:ℝ)^j)^d)) := by
  let f : X → ℝ≥0∞ := fun z => ENNReal.ofReal (1/(dist z x)^p)
  have hsub := punctured_ball_dyadic x R hR
  apply (lintegral_mono' (Measure.restrict_mono hsub le_rfl) (show f ≤ f from le_rfl)).trans
  apply (lintegral_iUnion_le (dyadicAnnulus x R) f).trans
  apply ENNReal.tsum_le_tsum
  intro j
  have hj : 0 < (2:ℝ)^j := by positivity
  have hj' : 0 < (2:ℝ)^(j+1) := by positivity
  have hrad : 0 < R/(2:ℝ)^j := div_pos hR hj
  have hradle : R/(2:ℝ)^j ≤ R := by
    apply div_le_self hR.le
    exact one_le_pow₀ (by norm_num : (1:ℝ)≤2)
  have hbound : ∀ z ∈ dyadicAnnulus x R j, f z ≤ ENNReal.ofReal (((2:ℝ)^(j+1)/R)^p) := by
    intro z hz
    have hp : 0 < dist z x := (div_pos hR hj').trans_le hz.1
    have hv : 1/dist z x ≤ (2:ℝ)^(j+1)/R := by
      apply (div_le_div_iff₀ hp hR).mpr
      have hh := (div_le_iff₀ hj').mp hz.1
      simpa [mul_comm] using hh
    apply ENNReal.ofReal_le_ofReal
    rw [←one_div_pow]
    exact pow_le_pow_left₀ (by positivity) hv p
  have hh : (∫⁻ z in dyadicAnnulus x R j, f z ∂μ) ≤
      ∫⁻ _ in dyadicAnnulus x R j, ENNReal.ofReal (((2:ℝ)^(j+1)/R)^p) ∂μ :=
    setLIntegral_mono' (dyadicAnnulus_measurable x R j) hbound
  rw [setLIntegral_const] at hh
  have hmass : μ (dyadicAnnulus x R j) ≤ ENNReal.ofReal (C*(R/(2:ℝ)^j)^d) := by
    apply (measure_mono (show dyadicAnnulus x R j ⊆ Metric.closedBall x (R/(2:ℝ)^j) from
      fun _ hz => hz.2)).trans
    exact growth _ hrad hradle
  apply hh.trans
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ ((2:ℝ)^(j+1)/R)^p)]
  exact mul_le_mul_right hmass _

#print axioms punctured_ball_dyadic
#print axioms dyadic_singular_lintegral
end
end KiwiLean.S0003
