import KiwiLean.R007.DilatedPinCovariance
import KiwiLean.P4a.FiniteSuper
import KiwiLean.P4a.SuperDensity
/-! A true moment greater than two for the finite Gaussian likelihood. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real Matrix KiwiLean.P4a
open scoped ENNReal RealInnerProductSpace Topology Matrix

theorem finite_super_endpoint {A : Matrix (Fin 2) (Fin 2) ℝ} (h : (1-A*Aᵀ).PosDef) :
    SuperDensity (Finite.base (Fin 2⊕Fin 2)) (Finite.law (joint A)) := by
  have hJ := joint_posDef h
  obtain ⟨c,hc,hc'⟩ := dilate_pair h
  let p:=c+1
  have hp : 2 < p := by dsimp [p];linarith
  have h0 : 0 < p := by linarith
  let S := joint A
  have hm := (Finite.ratio_continuous S).measurable
  refine ⟨p,hp,Finite.ratio S,hm,?_,Eventually.of_forall (fun _=> exp_pos _),Finite.law_withDensity hJ⟩
  rw [memLp_iff,eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr h0).ne' ENNReal.ofReal_ne_top
    hm.aestronglyMeasurable,ENNReal.toReal_ofReal h0.le]
  have en (x : (Fin 2⊕Fin 2) → ℝ) : 0 ≤ Finite.ratio S x := (exp_pos _).le
  simp_rw [Real.enorm_eq_ofReal (en _)]
  change ((∫⁻ x, (Finite.likelihood (joint A) x)^(c+1) ∂_)^ _) < ⊤
  rw [Finite.joint_positive_moment hJ hc']
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

#print axioms finite_super_endpoint
end KiwiLean.R007.Gaussian
