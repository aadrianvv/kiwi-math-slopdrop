import KiwiLean.S0002.StrongGauge
import KiwiLean.S0002.GaugeConvex
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Convexity at the **actual** perturbed squared gauge on all lines. The
line may cross the origin, where the ambient Hessian need not exist.
Positive or negative real homogeneity turns that whole line into an
explicit parabola instead. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real Set Filter NormedSpace
open scoped Topology

def trueGauge (ε : ℝ) (x : E) := ‖x‖*Real.exp (-ε*fEuclidean (normalize x))
theorem trueGauge_nonneg (ε : ℝ) (x : E) : 0≤trueGauge ε x := by unfold trueGauge;positivity
theorem trueGauge_eq_zero (ε : ℝ) (x : E) : trueGauge ε x=0 ↔ x=0 := by simp [trueGauge]
theorem trueGauge_smul (ε t : ℝ) (x : E) : trueGauge ε (t•x)=|t|*trueGauge ε x := by
  rcases lt_trichotomy 0 t with hp|rfl|hn
  · rw [trueGauge,trueGauge,normalize_smul_of_pos hp,norm_smul,Real.norm_eq_abs];ring
  · simp [trueGauge]
  · rw [trueGauge,trueGauge,normalize_smul_of_neg hn,fEuclidean_even,norm_smul,Real.norm_eq_abs];ring
theorem energy_eq_half_square (ε : ℝ) (x : E) : energyAt ε x=(trueGauge ε x)^2/2 := by
  unfold energyAt trueGauge
  rw [mul_pow,←exp_nat_mul]
  rw [show -2*ε*fEuclidean (normalize x)=(2:ℝ)*(-ε*fEuclidean (normalize x)) by ring]
  push_cast;ring
theorem energy_smul (ε t : ℝ) (x : E) : energyAt ε (t•x)=t^2*energyAt ε x := by
  rw [energy_eq_half_square,energy_eq_half_square,trueGauge_smul,mul_pow,sq_abs];ring

private theorem scale_second (A k : ℝ) (f : ℝ→ℝ) :
    deriv (deriv (fun t ↦ A*f (k*t))) 0=A*k^2*deriv (deriv f) 0 := by
  have H : deriv (fun t ↦ A*f (k*t))=fun t ↦ (A*k)*deriv f (k*t) := by
    funext t;rw [deriv_const_mul_field,deriv_comp_mul_left,smul_eq_mul];ring
  rw [H,deriv_const_mul_field,deriv_comp_mul_left,smul_eq_mul,mul_zero];ring

private theorem nonzero_hessian {ε : ℝ} (H : ∀u : E,‖u‖=1 →∀v : E,‖v‖=1 →
    (1/2:ℝ)<deriv (deriv (fun t ↦ energyAt ε (u+t•v))) 0) {x v : E} (hx : x≠0) (hv : v≠0) :
    0<deriv (deriv (fun t ↦ energyAt ε (x+t•v))) 0 := by
  let k := ‖v‖/‖x‖
  let f (t : ℝ) := energyAt ε (normalize x+t•normalize v)
  have nx := norm_pos_iff.mpr hx
  have kv : 0<k := div_pos (norm_pos_iff.mpr hv) nx
  have eq : (fun t : ℝ ↦ energyAt ε (x+t•v))=fun t ↦ ‖x‖^2*f (k*t) := by
    funext t;unfold f;rw [←energy_smul,smul_add,norm_smul_normalize,smul_smul]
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
theorem energy_line_strict {ε : ℝ} (H : ∀u : E,‖u‖=1 →∀v : E,‖v‖=1 →
    (1/2:ℝ)<deriv (deriv (fun t ↦ energyAt ε (u+t•v))) 0) (x v : E) (hv : v≠0) :
    StrictConvexOn ℝ univ (fun t : ℝ ↦ energyAt ε (x+t•v)) := by
  by_cases radial : ∃ t : ℝ,x+t•v=0
  · obtain ⟨t,ht⟩ := radial
    have X : x= -(t•v) := eq_neg_of_add_eq_zero_left ht
    have P := (trueGauge_nonneg ε v).lt_of_ne (Ne.symm (mt (trueGauge_eq_zero ε v).mp hv))
    have ev : 0<energyAt ε v := by rw [energy_eq_half_square];positivity
    have R : (fun s : ℝ ↦ energyAt ε (x+s•v))=fun s ↦ (s-t)^2*energyAt ε v := by
      funext s;rw [←energy_smul,X,sub_smul];congr 1;abel
    rw [R]
    apply strictConvexOn_of_deriv2_pos' convex_univ (by fun_prop)
    intro s _
    have G : deriv (fun s : ℝ ↦ (s-t)^2*energyAt ε v)=fun s ↦ (2*(s-t))*energyAt ε v := by
      funext s
      simpa using ((((hasDerivAt_id s).sub_const t).pow 2).mul_const (energyAt ε v)).deriv
    change 0<deriv (deriv (fun s : ℝ ↦ (s-t)^2*energyAt ε v)) s
    rw [G,((((hasDerivAt_id s).sub_const t).const_mul 2).mul_const (energyAt ε v)).deriv];positivity
  · push_neg at radial
    let f (t : ℝ) := energyAt ε (x+t•v)
    have C : Continuous f := by
      apply continuous_iff_continuousAt.mpr;intro t
      have c0 := (analytic_gauge ε (radial t)).continuousAt
      have cp : ContinuousAt (fun s : ℝ ↦ x+s•v) t := by fun_prop
      change ContinuousAt (fun s : ℝ ↦ energyAt ε (x+s•v)) t
      simp_rw [energy_eq_half_square]
      exact ((c0.comp cp).pow 2).div_const 2
    apply strictConvexOn_of_deriv2_pos' convex_univ C.continuousOn
    intro t _
    have Q : (fun s : ℝ ↦ f (t+s))=fun s ↦ energyAt ε ((x+t•v)+s•v) := by
      funext s;dsimp [f];rw [add_smul,add_assoc]
    have L := nonzero_hessian H (radial t) hv
    change 0<deriv (deriv f) t
    rw [←second_translate f t,Q];exact L

theorem physical_energy_convex : ∀ᶠ ε : ℝ in 𝓝 0,ConvexOn ℝ univ (energyAt ε) := by
  filter_upwards [energy_uniform_strong] with ε H
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  by_cases same : x=y
  · subst y;rw [←add_smul,←add_smul,hab,one_smul,one_smul]
  have v0 : y-x≠0 := sub_ne_zero.mpr same.symm
  have K := (energy_line_strict H x (y-x) v0).convexOn.2 (mem_univ (0:ℝ)) (mem_univ (1:ℝ)) ha hb hab
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,zero_smul,add_zero,one_smul,add_sub_cancel] at K
  have X : a•x+b•x=x := by rw [←add_smul,hab,one_smul]
  have W : x+b•(y-x)=a•x+b•y := by
    rw [smul_sub];nth_rw 1 [←X];abel
  simpa only [W,smul_eq_mul,add_sub_cancel_left] using K

/-- Literal triangle inequality and absolute homogeneity of the analytic
gauge. Its actual unit sublevel is thus a balanced convex unit ball. -/
theorem trueGauge_triangle : ∀ᶠ ε : ℝ in 𝓝 0,∀x y : E,trueGauge ε (x+y)≤trueGauge ε x+trueGauge ε y := by
  filter_upwards [physical_energy_convex] with ε H
  have sublevel : {x : E | energyAt ε x≤1/2}={x : E | trueGauge ε x≤1} := by
    rw [←GaugeConvex.squared_sublevel (trueGauge ε) (trueGauge_nonneg ε)]
    ext x;change energyAt ε x≤1/2 ↔ (trueGauge ε x)^2≤1
    rw [energy_eq_half_square];constructor <;> intro k <;> linarith
  have unit : Convex ℝ {x : E | trueGauge ε x≤1} := by
    rw [←sublevel];simpa using H.convex_le (1/2:ℝ)
  exact GaugeConvex.triangle_of_convex_unit (trueGauge ε) (trueGauge_nonneg ε) (trueGauge_eq_zero ε)
    (fun t x ht ↦ by rw [trueGauge_smul,abs_of_nonneg ht]) unit

#print axioms energy_line_strict
#print axioms physical_energy_convex
#print axioms trueGauge_triangle
end
end KiwiLean.S0002.PhysicalFourier
