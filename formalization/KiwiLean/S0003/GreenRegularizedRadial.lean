import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Congr

namespace KiwiLean.S0003
open scoped RealInnerProductSpace BigOperators
open Real
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def regularizedRadius (ε : ℝ) (x : E) := ‖x‖^2+ε^2

omit [InnerProductSpace ℝ E] in
theorem regularized_radius_pos {ε : ℝ} (he : 0 < ε) (x : E) :
    0 < regularizedRadius ε x := by unfold regularizedRadius; positivity

/-- Actual regularized radial power derivative, globally nonsingular. -/
theorem regularized_radial_fderiv (ε s : ℝ) (he : 0 < ε) (x : E) :
    HasFDerivAt (fun z : E => (regularizedRadius ε z)^s)
      ((2*s*(regularizedRadius ε x)^(s-1)) • innerSL ℝ x) x := by
  have H := ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (ε^2)).rpow_const
    (p:=s) (Or.inl (regularized_radius_pos he x).ne')
  change HasFDerivAt (fun z : E => (‖z‖^2+ε^2)^s)
    ((2*s*(‖x‖^2+ε^2)^(s-1)) • innerSL ℝ x) x
  have eq : ((2*s*(‖x‖^2+ε^2)^(s-1)) • innerSL ℝ x) =
      (s*(‖x‖^2+ε^2)^(s-1)) • (2 • innerSL ℝ x) := by
    ext z
    simp only [smul_apply,smul_eq_mul,innerSL_apply_apply,two_nsmul,add_apply]
    ring
  rw [eq]
  exact H

theorem regularized_radial_gradient_deriv (ε s : ℝ) (he : 0 < ε) (x v : E) :
    HasFDerivAt (fun z : E => (2*s*(regularizedRadius ε z)^(s-1))*⟪z,v⟫)
      (((2*s*(regularizedRadius ε x)^(s-1)) • innerSL ℝ v) +
        ((4*s*(s-1)*(regularizedRadius ε x)^(s-2)*⟪x,v⟫) • innerSL ℝ x)) x := by
  have H := (regularized_radial_fderiv ε (s-1) he x).const_mul (2*s)
  have V : HasFDerivAt (fun z : E => ⟪z,v⟫) (innerSL ℝ v) x := by
    convert (innerSL ℝ v).hasFDerivAt using 1
    funext z
    exact real_inner_comm _ _
  have M := H.mul V
  convert M using 1
  ext z
  simp only [add_apply,smul_apply,smul_eq_mul,innerSL_apply_apply]
  rw [show s-1-1=s-2 by ring]
  ring

theorem regularized_true_hessian_read (ε s : ℝ) (he : 0 < ε) (x v : E) :
    HasFDerivAt (fun z : E => fderiv ℝ (fun y : E => (regularizedRadius ε y)^s) z v)
      (((2*s*(regularizedRadius ε x)^(s-1)) • innerSL ℝ v) +
        ((4*s*(s-1)*(regularizedRadius ε x)^(s-2)*⟪x,v⟫) • innerSL ℝ x)) x := by
  convert regularized_radial_gradient_deriv ε s he x v using 1
  funext z
  rw [(regularized_radial_fderiv ε s he z).fderiv]
  simp only [smul_apply,smul_eq_mul,innerSL_apply_apply]

/-- The actual second directional derivatives have the expected trace. -/
theorem regularized_actual_laplacian {d : ℕ} (e : OrthonormalBasis (Fin d) ℝ E)
    (ε s : ℝ) (he : 0 < ε) (x : E) :
    ∑ i, fderiv ℝ (fun z : E => fderiv ℝ (fun y : E => (regularizedRadius ε y)^s) z (e i)) x (e i) =
      2*s*(d:ℝ)*(regularizedRadius ε x)^(s-1)+4*s*(s-1)*(regularizedRadius ε x)^(s-2)*‖x‖^2 := by
  have H (i : Fin d) := congrArg (fun L : E →L[ℝ] ℝ => L (e i)) (regularized_true_hessian_read ε s he x (e i)).fderiv
  have H' (i : Fin d) : fderiv ℝ (fun z : E => fderiv ℝ (fun y : E => (regularizedRadius ε y)^s) z (e i)) x (e i) =
      2*s*(regularizedRadius ε x)^(s-1)+4*s*(s-1)*(regularizedRadius ε x)^(s-2)*⟪x,e i⟫^2 := by
    rw [H i]
    simp only [add_apply,smul_apply,smul_eq_mul,innerSL_apply_apply]
    rw [real_inner_self_eq_norm_sq,e.orthonormal.1 i]
    norm_num
    ring
  simp_rw [H']
  rw [Finset.sum_add_distrib]
  have ES : (∑ i : Fin d, 4*s*(s-1)*(regularizedRadius ε x)^(s-2)*⟪x,e i⟫^2) =
      (4*s*(s-1)*(regularizedRadius ε x)^(s-2))*(∑ i : Fin d, ⟪x,e i⟫^2) := by
    rw [Finset.mul_sum]
  rw [ES,e.sum_sq_inner_left]
  simp
  ring

/-- Explicit algebraic expression for the regularized Newtonian/barrier
Laplacian. `a` is squared distance and `b` squared regularization scale. -/
theorem regularized_laplacian_factor (d : ℕ) (α a b : ℝ) (h : 0 < a+b) :
    let s := (α-(d:ℝ)+2)/2
    2*s*(d:ℝ)*(a+b)^(s-1)+4*s*(s-1)*a*(a+b)^(s-2) =
      -((d:ℝ)-2-α)*(α*a+(d:ℝ)*b)*(a+b)^((α-(d:ℝ))/2-1) := by
  dsimp only
  have E : (a+b)^((α-(d:ℝ)+2)/2-1) = (a+b)*(a+b)^((α-(d:ℝ))/2-1) := by
    calc
      _ = (a+b)^(1+((α-(d:ℝ))/2-1)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add h,Real.rpow_one]
  rw [E,show (α-(d:ℝ)+2)/2-2=(α-(d:ℝ))/2-1 by ring]
  ring

#print axioms regularized_radial_fderiv
#print axioms regularized_true_hessian_read
#print axioms regularized_actual_laplacian
#print axioms regularized_laplacian_factor
end
end KiwiLean.S0003
