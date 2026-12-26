import KiwiLean.R033.SpinEarliest
import KiwiLean.R033.ExteriorEnvelopeTail
import KiwiLean.P4b.FBMExistence

/-! A grid endpoint below zero rules out a large excursion in its
preceding cell, except on a Gaussian shell. We disintegrate at that
endpoint and translate the independent process to a fixed unit interval. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem grid_arg_control {u : ℝ} (un : u ≤ 0) : 0 ≤ -arg u ∧ -arg u ≤ -u := by
  have e : -arg u = (1 - exp u) / (1 + exp u) := by
    rw [arg,tanh_eq,neg_div',neg_sub]
    apply (div_eq_div_iff (by positivity) (by positivity)).mpr
    have d : exp (-(u/2)) * exp u = exp (u/2) := by rw [←exp_add]; congr 1; ring
    linear_combination 2 * d
  rw [e]
  have hn := Real.exp_le_one_iff.mpr un
  constructor
  · exact div_nonneg (sub_nonneg.mpr hn) (by positivity)
  refine (div_le_iff₀ (by positivity)).mpr ?_
  nlinarith [Real.add_one_le_exp u,exp_pos u]

def gridCellFailure (s h D : ℝ) : Set C(ℝ,ℝ) :=
  {y | y s ≤ 0} ∩ {y | ∀ t ∈ Icc (s-h) s, y t ≤ exp 1*h*D}ᶜ

theorem gridCellFailure_meas (s h D : ℝ) : MeasurableSet (gridCellFailure s h D) := by
  refine (measurableSet_le (ContinuousMap.measurable_eval s) measurable_const).inter
    (MeasurableSet.compl (IsClosed.measurableSet ?_))
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_le (continuous_eval_const t) continuous_const

theorem gridCellFailure_le (G : PathLaw stationary) (s : ℝ) {h D : ℝ}
    (hu : h ≤ 1) (dp : 0 ≤ D) :
    G.μ.real (G.path ⁻¹' gridCellFailure s h D) ≤ G.μ.real (exteriorEnvelope G D)ᶜ := by
  let Q := spinAnchor G s
  let B := gridCellFailure s h D
  let L := sechLift Q s
  have eq : G.μ.real (G.path ⁻¹' B) =
      (G.μ.prod (gaussianReal 0 1)).real (L ⁻¹' B) := by
    have m := gridCellFailure_meas s h D
    rw [measureReal_def,measureReal_def,←Measure.map_apply G.path_meas m,
      G.path_law_unique Q,←(sechLift_preserving Q s).map_eq,
      Measure.map_apply (sechLift_preserving Q s).measurable m]
  have sub : L ⁻¹' B ⊆ (exteriorEnvelope G D)ᶜ ×ˢ (univ : Set ℝ) := by
    intro z hz
    refine ⟨?_,mem_univ _⟩
    intro good
    have zn : z.2 ≤ 0 := by
      have g : sechLift Q s z s ≤ 0 := hz.1
      rwa [sechLift_self] at g
    apply hz.2
    intro t ht
    let u := t-s
    have un : u ≤ 0 := sub_nonpos.mpr ht.2
    have uh : -u ≤ h := by unfold u; linarith [ht.1]
    have gt : -G.X u z.1 ≤ exp (-u/2)*D := by
      have m := good.2 u un
      simpa only [neg_one_mul,ouGain,sub_zero] using m
    obtain ⟨an,au⟩ := grid_arg_control un
    have p : stationary t s * z.2 ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr (cosh_pos _)).le zn
    change arg u * G.X u z.1 + stationary t s * z.2 ≤ _
    have b : exp (-u/2) ≤ exp 1 := Real.exp_le_exp.mpr (by linarith)
    refine (add_le_of_nonpos_right p).trans ?_
    rw [←neg_mul_neg (arg u),mul_comm (exp 1) h,mul_assoc]
    exact (mul_le_mul_of_nonneg_left gt an).trans (mul_le_mul (au.trans uh)
      (mul_le_mul_of_nonneg_right b dp) (by positivity) (an.trans (au.trans uh)))
  rw [eq]
  refine (measureReal_mono sub).trans_eq ?_
  rw [measureReal_def,Measure.prod_prod,measure_univ,mul_one]
  rfl

theorem gridCellFailure_tail (G : PathLaw stationary) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (s : ℝ) {h D : ℝ}, h ≤ 1 → 0 ≤ D →
      G.μ.real (G.path ⁻¹' gridCellFailure s h D) ≤ B * exp (-D) := by
  obtain ⟨F⟩ := exists_fbm (1/2) (by constructor <;> norm_num)
  obtain ⟨B,bp,tail⟩ := exteriorEnvelope_tail F G zero_lt_one
  refine ⟨B,bp,fun s h D hu dp => (gridCellFailure_le G s hu dp).trans ?_⟩
  simpa only [one_mul] using tail D dp

#print axioms gridCellFailure_tail
end KiwiLean.R033
