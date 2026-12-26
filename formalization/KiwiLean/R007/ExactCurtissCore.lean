import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Prokhorov
/-! Identifying a subsequential limit of real probability measures using
literal Gaussian MGFs; no moment-determinacy assumption. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.PartitionCurtiss
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped ENNReal NNReal Topology BoundedContinuousFunction RealInnerProductSpace

theorem measure_eq_gaussian_of_mgf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (m : ℝ) (s : ℝ≥0)
    (h : ∀ t : ℝ, mgf id μ t = exp (m*t+(s:ℝ)*t^2/2)) :
    μ = gaussianReal m s := by
  have E : mgf id μ = mgf id (gaussianReal m s) := by
    funext t;rw [mgf_id_gaussianReal];exact h t
  have S := integrableExpSet_eq_of_mgf E
  rw [integrableExpSet_id_gaussianReal] at S
  apply Measure.ext_of_charFun
  funext t
  rw [←complexMGF_id_mul_I,←complexMGF_id_mul_I]
  apply eqOn_complexMGF_of_mgf E
  simp [S]

def clippedExp (t : ℝ) (k : ℕ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => min (exp (t*x)) (k:ℝ),by fun_prop⟩ k fun x y => by
    change dist (min _ (k:ℝ)) (min _ (k:ℝ)) ≤ _
    rw [Real.dist_eq,abs_le]
    have Q (z:ℝ):0≤min (exp (t*z)) (k:ℝ):=le_min (exp_pos _).le (Nat.cast_nonneg _)
    constructor <;> linarith only[Q x,Q y,min_le_right (exp (t*x)) (k:ℝ),min_le_right (exp (t*y)) (k:ℝ)]

theorem mgf_to_clipped {μ:Measure ℝ} [IsFiniteMeasure μ] {t B:ℝ}
    (i₁:Integrable (fun x:ℝ=>exp (t*x)) μ)
    (i₂:Integrable (fun x:ℝ=>exp ((2*t)*x)) μ)
    (h₂:(∫x,exp ((2*t)*x) ∂μ)≤B) {k:ℕ}(kp:0<k):
    0≤mgf id μ t -(∫x,clippedExp t k x ∂μ) ∧
       mgf id μ t -(∫x,clippedExp t k x ∂μ)≤B/k:=by
  have pk:0<(k:ℝ):=by exact_mod_cast kp
  have W := (clippedExp t k).integrable (μ:=μ)
  have ss : ∀x:ℝ, exp ((2*t)*x)= exp (t*x)^2 := by
    intro x;rw[sq,←exp_add];congr 1;ring
  have h x : exp (t*x)-clippedExp t k x≤exp ((2*t)*x)/k:=by
    change exp (t*x)-min (exp (t*x)) (k:ℝ)≤_
    by_cases H:exp (t*x)≤(k:ℝ)
    · rw[min_eq_left H,sub_self];positivity
    · rw[min_eq_right (le_of_not_ge H),le_div_iff₀ pk,ss]
      have a : (k:ℝ)≤exp (t*x) := (lt_of_not_ge H).le
      nlinarith only[mul_le_mul_of_nonneg_left a (exp_pos (t*x)).le,sq_nonneg (k:ℝ)]
  have U:=integral_mono (i₁.sub W) (i₂.div_const (k:ℝ)) h
  change (∫ x, exp (t*x)-clippedExp t k x ∂μ) ≤ _ at U
  rw [integral_sub i₁ W,integral_div] at U
  refine ⟨sub_nonneg.mpr (integral_mono W i₁ (fun x=>min_le_left _ _)),?_⟩
  exact U.trans (div_le_div_of_nonneg_right h₂ pk.le)

#print axioms measure_eq_gaussian_of_mgf
#print axioms mgf_to_clipped
end KiwiLean.R007.PartitionCurtiss
