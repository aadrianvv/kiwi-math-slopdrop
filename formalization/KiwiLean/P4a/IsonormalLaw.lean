import KiwiLean.P4a.IsonormalProcess
import KiwiLean.P4a.FiniteDensity
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence

/-! Exact finite vector laws and independence of orthogonal subfamilies. -/
namespace KiwiLean.P4a.Isonormal
open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace
noncomputable section

variable {ι Ω E S T : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : E →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
include hJ

theorem eval_cov (x y : E) : cov[⇑(J x),⇑(J y); P] = ⟪x,y⟫ := by
  let _ := (hJ x).hasGaussianLaw.isProbabilityMeasure
  rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _),eval_mean hJ,zero_mul,sub_zero]
  exact eval_inner J x y

theorem eval_law [Fintype ι] [DecidableEq ι] (u : ι → E) {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) (hg : ∀ i j, ⟪u i,u j⟫ = A i j) :
    HasLaw (fun ω i ↦ J (u i) ω) (Finite.law A) P := by
  let _ := (hJ 0).hasGaussianLaw.isProbabilityMeasure
  let X := fun ω i ↦ J (u i) ω
  have hX : HasGaussianLaw X P := eval_gaussian hJ u
  let e := EuclideanSpace.equiv ι ℝ
  let Y := fun ω ↦ e.symm (X ω)
  have hY : HasGaussianLaw Y P := hX.map_equiv_fun e.symm
  have hm (i : ι) : MemLp (fun ω ↦ X ω i) 2 P := Lp.memLp _
  have hc (i j : ι) : cov[fun ω ↦ X ω i,fun ω ↦ X ω j; P] = A i j :=
    (eval_cov hJ _ _).trans (hg i j)
  have hcov (x y : EuclideanSpace ℝ ι) :
      covarianceBilin (P.map Y) x y = x ⬝ᵥ A *ᵥ y := by
    refine (covarianceBilin_apply_pi (X := fun i ω ↦ X ω i) hm x y).trans ?_
    simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,hc]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hmean : ∫ ω, X ω ∂P = 0 := by
    ext i
    rw [eval_integral (fun i ↦ (hm i).integrable (by norm_num))]
    exact eval_mean hJ (u i)
  have hlaw : P.map Y = multivariateGaussian 0 A := by
    let _ := hY.isGaussian_map
    apply IsGaussian.ext
    · rw [integral_map hY.aemeasurable (by fun_prop),integral_id_multivariateGaussian']
      change ∫ ω, e.symm.toContinuousLinearMap (X ω) ∂P = 0
      rw [ContinuousLinearMap.integral_comp_comm _ hX.integrable,hmean,map_zero]
    ext x y
    rw [hcov,covarianceBilin_multivariateGaussian hA]
  refine ⟨hX.aemeasurable,?_⟩
  change P.map X = (multivariateGaussian 0 A).map e
  rw [← hlaw,AEMeasurable.map_map_of_aemeasurable (by fun_prop) hY.aemeasurable]
  simp [Function.comp_def,Y]

theorem eval_indep (u : S → E) (v : T → E) (hc : ∀ s t, ⟪u s,v t⟫ = 0) :
    IndepFun (fun ω s ↦ J (u s) ω) (fun ω t ↦ J (v t) ω) P := by
  let X := fun s ω ↦ J (u s) ω
  let Y := fun t ω ↦ J (v t) ω
  have hg : IsGaussianProcess (Sum.elim X Y) P := by
    apply (eval_process hJ (Sum.elim u v)).congr
    rintro (s|t) <;> exact Filter.EventuallyEq.rfl
  exact hg.indepFun_of_covariance_eq_zero
    (fun s ↦ (hJ (u s)).aemeasurable) (fun t ↦ (hJ (v t)).aemeasurable)
    (fun s t ↦ (eval_cov hJ _ _).trans (hc s t))

#print axioms eval_law
#print axioms eval_indep
end
end KiwiLean.P4a.Isonormal
