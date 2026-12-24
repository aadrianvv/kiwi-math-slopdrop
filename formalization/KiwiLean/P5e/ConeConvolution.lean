import KiwiLean.P5e.ConeSurvival
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! Drop the second half of a survival constraint. The endpoint at doubled
time is dominated by the normalized convolution of the initial survivor
distribution with one free Gaussian. This choice of normalization gives
the sharp moment recurrence, with coefficient one, not two. -/
namespace KiwiLean.P5e.Cone
open MeasureTheory Set Real Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def blend (z : E × E) : E := (√2 : ℝ)⁻¹ • (z.1+z.2)

private theorem blend_square (x y : E) :
    ‖blend (x,y)‖^2 = (‖x‖^2 + 2 * inner ℝ x y + ‖y‖^2) / 2 := by
  change ‖(√2 : ℝ)⁻¹ • (x+y)‖^2 = _
  rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,inv_pow,
    Real.sq_sqrt (by norm_num),norm_add_sq_real]
  ring

variable [MeasurableSpace E] {G : Measure E} [IsProbabilityMeasure G]

theorem blend_price [CompleteSpace E] (hi : Integrable (fun y ↦ y) G)
    (hz : (∫ y, y ∂G) = 0) (hg : Integrable (fun y ↦ ‖y‖^2) G) (x : E) :
    Integrable (fun y ↦ ‖blend (x,y)‖^2) G ∧
    (∫ y, ‖blend (x,y)‖^2 ∂G) = (‖x‖^2 + ∫ y, ‖y‖^2 ∂G) / 2 := by
  have hh := (hi.const_inner (𝕜 := ℝ) x).const_mul (2:ℝ)
  have hi₀ : (∫ y, inner ℝ x y ∂G) = 0 := by
    have he := (innerSL ℝ x).integral_comp_comm hi
    rw [hz,map_zero] at he
    exact he
  have hc := integrable_const (μ := G) (‖x‖^2)
  simp_rw [blend_square]
  refine ⟨((hc.add hh).add hg).div_const _,?_⟩
  have hc' : Integrable (fun y ↦ ‖x‖^2 + 2 * inner ℝ x y) G := hc.add hh
  rw [integral_div,integral_add hc' hg,integral_add hc hh,
    integral_const_mul,hi₀,integral_const,
    probReal_univ,one_smul,mul_zero,add_zero]

variable [BorelSpace E] [SecondCountableTopology E]
    {ρ σ : Measure E} [IsFiniteMeasure ρ]

theorem blend_meas : Measurable (blend (E := E)) := by unfold blend; fun_prop

theorem blend_moment [CompleteSpace E] (hi : Integrable (fun y ↦ y) G)
    (hz : (∫ y, y ∂G) = 0) (hg : Integrable (fun y ↦ ‖y‖^2) G)
    (hr : Integrable (fun y ↦ ‖y‖^2) ρ) (hs : σ ≤ (ρ.prod G).map blend) :
    2 * (∫ y, ‖y‖^2 ∂σ) ≤ (∫ y, ‖y‖^2 ∂ρ) + ρ.real univ * (∫ y, ‖y‖^2 ∂G) := by
  have hh := blend_price hi hz hg
  have hm : Measurable (fun z : E × E ↦ ‖blend z‖^2) := blend_meas.norm.pow_const _
  have hp : Integrable (fun z ↦ ‖blend z‖^2) (ρ.prod G) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall (fun x ↦ (hh x).1),?_⟩
    simp_rw [Real.norm_of_nonneg (sq_nonneg _),fun x ↦ (hh x).2]
    exact (hr.add (integrable_const _)).div_const _
  have hq : Measurable (fun y : E ↦ ‖y‖^2) := measurable_id.norm.pow_const _
  have hx := (integrable_map_measure hq.aestronglyMeasurable
    (blend_meas.aemeasurable (μ := ρ.prod G))).mpr hp
  have hu := integral_mono_measure hs (Eventually.of_forall fun y ↦ sq_nonneg ‖y‖) hx
  rw [integral_map blend_meas.aemeasurable hq.aestronglyMeasurable,
    integral_prod _ hp] at hu
  simp_rw [fun x ↦ (hh x).2] at hu
  rw [integral_div,integral_add hr (integrable_const _),integral_const,smul_eq_mul] at hu
  linarith only [hu]

theorem blend_mass {A : Set E} (hA : MeasurableSet A)
    (hs : σ ≤ (ρ.prod G).map blend) {B : ℝ} (hb : 0 ≤ B)
    (hd : ∀ x : E, G.real {y | blend (x,y) ∈ A} ≤ B) :
    σ.real A ≤ B * ρ.real univ := by
  have hm := blend_meas (E := E)
  have he : σ A ≤ ENNReal.ofReal B * ρ univ := by
    refine (hs A).trans ?_
    rw [Measure.map_apply hm hA,Measure.prod_apply (hA.preimage hm),← lintegral_const]
    refine lintegral_mono (fun x ↦ ?_)
    change G {y | blend (x,y) ∈ A} ≤ _
    have hu := ENNReal.ofReal_le_ofReal (hd x)
    rw [ofReal_measureReal (measure_ne_top G _)] at hu
    exact hu
  exact (ENNReal.toReal_mono (by finiteness) he).trans_eq
    (by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hb]; rfl)

#print axioms blend_moment
#print axioms blend_mass
end
end KiwiLean.P5e.Cone
