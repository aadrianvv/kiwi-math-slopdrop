import KiwiLean.S0002.GaugeConvex
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! A positive even two-homogeneous function with positive line Hessian
on the unit sphere is globally strictly convex on every nonconstant
line; no regularity of its ambient Hessian at zero is needed. -/
namespace KiwiLean.S0002.GaugeCriterion
noncomputable section
open Real Set Filter NormedSpace
open scoped Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem scale_second (A k : ℝ) (f : ℝ→ℝ) :
    deriv (deriv (fun t ↦ A*f (k*t))) 0=A*k^2*deriv (deriv f) 0 := by
  have H : deriv (fun t ↦ A*f (k*t))=fun t ↦ (A*k)*deriv f (k*t) := by
    funext t;rw [deriv_const_mul_field,deriv_comp_mul_left,smul_eq_mul];ring
  rw [H,deriv_const_mul_field,deriv_comp_mul_left,smul_eq_mul,mul_zero];ring

private theorem nonzero_hessian (Q : E→ℝ) (scale : ∀t : ℝ,∀x : E,Q (t•x)=t^2*Q x) (H : ∀u : E,‖u‖=1 →∀v : E,‖v‖=1 →
    (1/2:ℝ)<deriv (deriv (fun t : ℝ ↦ Q (u+t•v))) 0) {x v : E} (hx : x≠0) (hv : v≠0) :
    0<deriv (deriv (fun t : ℝ ↦ Q (x+t•v))) 0 := by
  let k := ‖v‖/‖x‖
  let f (t : ℝ) := Q (NormedSpace.normalize x+t•NormedSpace.normalize v)
  have nx := norm_pos_iff.mpr hx
  have kv : 0<k := div_pos (norm_pos_iff.mpr hv) nx
  have eq : (fun t : ℝ ↦ Q (x+t•v))=fun t ↦ ‖x‖^2*f (k*t) := by
    funext t;unfold f;rw [←scale,smul_add,norm_smul_normalize,smul_smul]
    have K : ‖x‖*(k*t)=t*‖v‖ := by dsimp [k];field_simp [nx.ne']
    rw [K,←smul_smul,norm_smul_normalize]
  rw [eq,scale_second]
  have P := H _ (norm_normalize hx) _ (norm_normalize hv)
  exact mul_pos (mul_pos (sq_pos_of_pos nx) (sq_pos_of_pos kv)) (lt_trans (by norm_num) P)

private theorem second_translate (f : ℝ→ℝ) (a : ℝ) :
    deriv (deriv (fun t ↦ f (a+t))) 0=deriv (deriv f) a := by
  rw [funext (deriv_comp_const_add f a),deriv_comp_const_add,add_zero]

/-- Every nonconstant affine line, including radial lines through the
origin, gives an everywhere strictly convex one-variable function. -/
theorem energy_line_strict (Q : E→ℝ) (Qpos : ∀x : E,x≠0→0<Q x)
    (Qcont : ∀x : E,x≠0→ContinuousAt Q x) (scale : ∀t : ℝ,∀x : E,Q (t•x)=t^2*Q x) (H : ∀u : E,‖u‖=1 →∀v : E,‖v‖=1 →
    (1/2:ℝ)<deriv (deriv (fun t : ℝ ↦ Q (u+t•v))) 0) (x v : E) (hv : v≠0) :
    StrictConvexOn ℝ univ (fun t : ℝ ↦ Q (x+t•v)) := by
  by_cases radial : ∃ t : ℝ,x+t•v=0
  · obtain ⟨t,ht⟩ := radial
    have X : x= -(t•v) := eq_neg_of_add_eq_zero_left ht
    have ev := Qpos v hv
    have R : (fun s : ℝ ↦ Q (x+s•v))=fun s ↦ (s-t)^2*Q v := by
      funext s;rw [←scale,X,sub_smul];congr 1;abel
    rw [R]
    apply strictConvexOn_of_deriv2_pos' convex_univ (by fun_prop)
    intro s _
    have G : deriv (fun s : ℝ ↦ (s-t)^2*Q v)=fun s ↦ (2*(s-t))*Q v := by
      funext s
      simp
    change 0<deriv (deriv (fun s : ℝ ↦ (s-t)^2*Q v)) s
    rw [G]
    have dh : HasDerivAt (fun a:ℝ ↦ 2*(a-t)*Q v) (2 * 1 * Q v) s :=
      (((hasDerivAt_id s).sub_const t).const_mul 2).mul_const (Q v)
    rw [dh.deriv];positivity
  · push Not at radial
    let f (t : ℝ) := Q (x+t•v)
    have C : Continuous f := by
      apply continuous_iff_continuousAt.mpr;intro t
      let l : ℝ→E := fun s=>x+s•v
      have cl : ContinuousAt l t := by unfold l; fun_prop
      have cq : ContinuousAt Q (l t) := Qcont _ (radial t)
      exact cq.comp cl
    apply strictConvexOn_of_deriv2_pos' convex_univ C.continuousOn
    intro t _
    have translate : (fun s : ℝ ↦ f (t+s))=fun s ↦ Q ((x+t•v)+s•v) := by
      funext s;dsimp [f];rw [add_smul,add_assoc]
    have L := nonzero_hessian Q scale H (radial t) hv
    change 0<deriv (deriv f) t
    rw [←second_translate f t,translate];exact L

theorem energy_convex (Q : E→ℝ) (Qpos : ∀x : E,x≠0→0<Q x)
    (Qcont : ∀x : E,x≠0→ContinuousAt Q x) (scale : ∀t : ℝ,∀x : E,Q (t•x)=t^2*Q x)
    (H : ∀u : E,‖u‖=1 →∀v : E,‖v‖=1 → (1/2:ℝ)<deriv (deriv (fun t : ℝ ↦ Q (u+t•v))) 0) :
    ConvexOn ℝ univ Q := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  by_cases same : x=y
  · subst y;rw [←add_smul,←add_smul,hab,one_smul,one_smul]
  have v0 : y-x≠0 := sub_ne_zero.mpr (Ne.symm same)
  have K := (energy_line_strict Q Qpos Qcont scale H x (y-x) v0).convexOn.2 (mem_univ (0:ℝ)) (mem_univ (1:ℝ)) ha hb hab
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,zero_smul,add_zero,one_smul,add_sub_cancel] at K
  have X : a•x+b•x=x := by rw [←add_smul,hab,one_smul]
  have W : x+b•(y-x)=a•x+b•y := by
    rw [smul_sub];nth_rw 1 [←X];abel
  simpa only [W,smul_eq_mul,add_sub_cancel_left] using K

#print axioms energy_line_strict
#print axioms energy_convex
end
end KiwiLean.S0002.GaugeCriterion
