import KiwiLean.S0003.DyadicKernelSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! Dyadic exterior integral under polynomial upper volume growth.
For p=d+k> d the far-field kernel is integrable and scales as R⁻ᵏ.
This covers the exterior convolution of Newtonian kernels in d≥5. -/
namespace KiwiLean.S0003
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def exteriorAnnulus (x : X) (R : ℝ) (j : ℕ) :=
  {z | R*(2:ℝ)^j ≤ dist z x ∧ dist z x ≤ R*(2:ℝ)^(j+1)}

theorem exteriorAnnulus_measurable (x : X) (R : ℝ) (j : ℕ) :
    MeasurableSet (exteriorAnnulus x R j) := by
  have hd : Measurable (fun z : X => dist z x) := (continuous_id.dist continuous_const).measurable
  exact (measurableSet_le measurable_const hd).inter (measurableSet_le hd measurable_const)

omit [MeasurableSpace X] [BorelSpace X] in
theorem exterior_dyadic (x : X) (R : ℝ) (hR : 0 < R) :
    {z | R ≤ dist z x} ⊆ ⋃ j, exteriorAnnulus x R j := by
  intro z hz
  have hex : ∃ j : ℕ, dist z x ≤ R*(2:ℝ)^(j+1) := by
    have H := (tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))) (dist z x/R)
    obtain ⟨j,hj⟩ := H.exists
    refine ⟨j,?_⟩
    have h := (div_le_iff₀ hR).mp hj
    rw [pow_succ]
    nlinarith [mul_nonneg hR.le (show 0 ≤ (2:ℝ)^j by positivity)]
  let j := Nat.find hex
  refine mem_iUnion.mpr ⟨j,?_,Nat.find_spec hex⟩
  by_cases hj : j=0
  · rw [hj,pow_zero,mul_one];exact hz
  have hj' : j-1 < j := by omega
  have hh := Nat.find_min hex hj'
  have hj1 : j-1+1=j := by omega
  rw [hj1] at hh
  exact le_of_not_ge hh

theorem exterior_singular_lintegral (μ : Measure X) (x : X) (R C : ℝ)
    (hR : 0 < R) (d p : ℕ)
    (growth : ∀ r : ℝ, 0 < r → μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C*r^d)) :
    ∫⁻ z in {z | R ≤ dist z x}, ENNReal.ofReal (1/(dist z x)^p) ∂μ ≤
      ∑' j : ℕ, ENNReal.ofReal ((1/(R*(2:ℝ)^j)^p)*(C*(R*(2:ℝ)^(j+1))^d)) := by
  let f : X → ℝ≥0∞ := fun z => ENNReal.ofReal (1/(dist z x)^p)
  apply (lintegral_mono' (Measure.restrict_mono (exterior_dyadic x R hR) le_rfl) (show f ≤ f from le_rfl)).trans
  apply (lintegral_iUnion_le (exteriorAnnulus x R) f).trans
  apply ENNReal.tsum_le_tsum
  intro j
  have hrad : 0 < R*(2:ℝ)^j := by positivity
  have hrup : 0 < R*(2:ℝ)^(j+1) := by positivity
  have hbound : ∀ z ∈ exteriorAnnulus x R j,
      f z ≤ ENNReal.ofReal (1/(R*(2:ℝ)^j)^p) := by
    intro z hz
    exact ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le (pow_pos hrad _) (pow_le_pow_left₀ hrad.le hz.1 _))
  have hh : (∫⁻ z in exteriorAnnulus x R j, f z ∂μ) ≤
      ∫⁻ _ in exteriorAnnulus x R j, ENNReal.ofReal (1/(R*(2:ℝ)^j)^p) ∂μ :=
    setLIntegral_mono' (exteriorAnnulus_measurable x R j) hbound
  rw [setLIntegral_const] at hh
  have hmass : μ (exteriorAnnulus x R j) ≤ ENNReal.ofReal (C*(R*(2:ℝ)^(j+1))^d) :=
    (measure_mono (show exteriorAnnulus x R j ⊆ Metric.closedBall x (R*(2:ℝ)^(j+1)) from fun _ hz => hz.2)).trans (growth _ hrup)
  apply hh.trans
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 1/(R*(2:ℝ)^j)^p)]
  exact mul_le_mul_right hmass _

#print axioms exterior_dyadic
#print axioms exterior_singular_lintegral
end
end KiwiLean.S0003
