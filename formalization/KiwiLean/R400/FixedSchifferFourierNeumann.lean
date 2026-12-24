import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic.NormNum

/-!
# An exact absolutely summable coefficient solve for small Beltrami data

Fourier convolution is a bounded operator on ℓ¹, and a pointwise
multiplier of norm at most one is contractive. Thus the *actual*
coefficient equation a = μ + μ * (m a) has a unique ℓ¹ solution
of norm at most ‖μ‖/(1-‖μ‖). The torus Beltrami multiplier and
termwise differentiated synthesis consume this exact equation.
-/

namespace KiwiLean.R400.FixedSchifferFourierNeumann

open scoped lp NNReal ENNReal Topology
open Complex Set Metric Function
noncomputable section

abbrev Coefficients (G : Type*) := ℓ¹(G,ℂ)

variable {G : Type*}

theorem coefficient_norm (a : Coefficients G) : ‖a‖=∑' i, ‖a i‖ := by
  simpa using (lp.norm_eq_tsum_rpow (p:=1) (by simp : 0 < (1:ℝ≥0∞).toReal) a)

theorem summable_coefficient_norm (a : Coefficients G) : Summable (fun i => ‖a i‖) := by
  simpa using a.2.summable

private theorem coeff_mem_of_summable {a : G→ℂ} (h : Summable (fun i => ‖a i‖)) :
    Memℓp a 1 := by simpa [Memℓp] using h

def coefficientMultiplier (m : G→ℂ) (bound : ∀ i, ‖m i‖≤1)
    (a : Coefficients G) : Coefficients G :=
  ⟨fun i => m i*a i,coeff_mem_of_summable (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun i => by
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (bound i)) (summable_coefficient_norm a))⟩

theorem multiplier_norm_le (m : G→ℂ) (bound : ∀ i, ‖m i‖≤1) (a : Coefficients G) :
    ‖coefficientMultiplier m bound a‖≤‖a‖ := by
  rw [coefficient_norm,coefficient_norm]
  apply (summable_coefficient_norm (coefficientMultiplier m bound a)).tsum_le_tsum _
    (summable_coefficient_norm a)
  intro i
  change ‖m i*a i‖≤‖a i‖
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (bound i)

def multiplierCLM (m : G→ℂ) (bound : ∀ i, ‖m i‖≤1) :
    Coefficients G →L[ℂ] Coefficients G :=
  LinearMap.mkContinuous
    {toFun := coefficientMultiplier m bound
     map_add' := by intro a b; apply lp.ext; funext i; exact mul_add _ _ _
     map_smul' := by
       intro r a
       apply lp.ext
       funext i
       change m i*(r*a i)=r*(m i*a i)
       rw [← mul_assoc,mul_comm (m i) r,mul_assoc]}
    1 (fun a => by
      change ‖coefficientMultiplier m bound a‖≤1*‖a‖
      simpa only [one_mul] using multiplier_norm_le m bound a)

section Convolution
variable [AddCommGroup G]

def shiftIndex (j : G) : G ≃ G where
  toFun i := i-j
  invFun i := i+j
  left_inv _ := sub_add_cancel _ _
  right_inv _ := add_sub_cancel_right _ _

def coefficientShift (j : G) (a : Coefficients G) : Coefficients G :=
  ⟨fun i => a (i-j),coeff_mem_of_summable <|
    ((shiftIndex j).summable_iff).2 (summable_coefficient_norm a)⟩

theorem shift_norm (j : G) (a : Coefficients G) : ‖coefficientShift j a‖=‖a‖ := by
  rw [coefficient_norm,coefficient_norm]
  exact (shiftIndex j).tsum_eq (fun i => ‖a i‖)

private theorem shift_add (j : G) (a b : Coefficients G) :
    coefficientShift j (a+b) = coefficientShift j a+coefficientShift j b := rfl

private theorem shift_smul (j : G) (r : ℂ) (a : Coefficients G) :
    coefficientShift j (r • a)=r • coefficientShift j a := rfl

theorem summable_shift_norms (a b : Coefficients G) :
    Summable (fun j => ‖(a j) • coefficientShift j b‖) := by
  simpa only [norm_smul,shift_norm] using (summable_coefficient_norm a).mul_right ‖b‖

theorem summable_shift_terms (a b : Coefficients G) :
    Summable (fun j => (a j) • coefficientShift j b) :=
  (summable_shift_norms a b).of_norm

def coefficientConvolution (a b : Coefficients G) : Coefficients G :=
  ∑' j, (a j) • coefficientShift j b

theorem convolution_apply (a b : Coefficients G) (i : G) :
    coefficientConvolution a b i=∑' j, a j*b (i-j) := by
  let eval : Coefficients G →L[ℂ] ℂ := lp.evalCLM ℂ (fun _ : G => ℂ) 1 i
  change eval (∑' j, a j • coefficientShift j b) = _
  rw [eval.map_tsum (summable_shift_terms a b)]
  rfl

theorem convolution_norm (a b : Coefficients G) :
    ‖coefficientConvolution a b‖≤‖a‖*‖b‖ := by
  calc
    ‖coefficientConvolution a b‖≤∑' j, ‖(a j) • coefficientShift j b‖ :=
      norm_tsum_le_tsum_norm (summable_shift_norms a b)
    _ = ‖a‖*‖b‖ := by
      simp only [norm_smul,shift_norm]
      rw [(summable_coefficient_norm a).tsum_mul_right,← coefficient_norm]

def convolutionCLM (a : Coefficients G) : Coefficients G →L[ℂ] Coefficients G :=
  LinearMap.mkContinuous
    {toFun := coefficientConvolution a
     map_add' := by
       intro b c
       unfold coefficientConvolution
       rw [← Summable.tsum_add (summable_shift_terms a b) (summable_shift_terms a c)]
       simp only [shift_add,smul_add]
     map_smul' := by
       intro r b
       change (∑' j, a j • coefficientShift j (r • b))=r • (∑' j, a j • coefficientShift j b)
       rw [← (summable_shift_terms a b).tsum_const_smul r]
       simp only [shift_smul,smul_comm (a _) r]}
    ‖a‖ (convolution_norm a)

theorem exists_schiffer_beltrami_coefficients
    (μ : Coefficients G) (m : G→ℂ) (unit : ∀ i, ‖m i‖≤1) (small : ‖μ‖<1) :
    ∃ a : Coefficients G, a=μ+coefficientConvolution μ (coefficientMultiplier m unit a) ∧
      ‖a‖≤‖μ‖/(1-‖μ‖) := by
  let T : Coefficients G →L[ℂ] Coefficients G := (convolutionCLM μ).comp (multiplierCLM m unit)
  let F : Coefficients G → Coefficients G := fun a => μ+T a
  have Tbound (a : Coefficients G) : ‖T a‖≤‖μ‖*‖a‖ :=
    (convolution_norm μ (coefficientMultiplier m unit a)).trans
      (mul_le_mul_of_nonneg_left (multiplier_norm_le m unit a) (norm_nonneg μ))
  have ctr : ContractingWith ‖μ‖₊ F := by
    refine ⟨small,LipschitzWith.of_dist_le_mul (fun a b => ?_)⟩
    rw [dist_eq_norm,dist_eq_norm]
    change ‖(μ+T a)-(μ+T b)‖≤‖μ‖*‖a-b‖
    rw [add_sub_add_left_eq_sub,← map_sub]
    exact Tbound _
  let a := ContractingWith.fixedPoint F ctr
  have fixed : F a=a := ctr.fixedPoint_isFixedPt
  refine ⟨a,fixed.symm,?_⟩
  have b := ctr.dist_fixedPoint_le (0:Coefficients G)
  simpa only [F,a,dist_eq_norm,map_zero,sub_zero,add_zero,zero_sub,norm_neg,coe_nnnorm] using b

end Convolution
end
end KiwiLean.R400.FixedSchifferFourierNeumann
