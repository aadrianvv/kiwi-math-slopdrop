import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! The positive real lift (including winding) of an interval on the unit
circle after an arbitrary change of its interior base point. The expression
uses arguments only in the open right half-plane, so no artificial branch
cut appears, even when the new arc occupies more than a semicircle. -/
namespace KiwiLean.R404.Triangular.Drive.ArcRead.Recenter
open Real Set Filter
open scoped Topology ComplexConjugate
noncomputable section

def circle (t : ℝ) : ℂ := Complex.exp ((t:ℂ)*Complex.I)
def M (a z : ℂ) : ℂ := (z-a)/(1-conj a*z)
def correction (a z : ℂ) : ℝ := -2*Complex.arg (1-conj a*z)
def width (a z : ℂ) (t : ℝ) : ℝ := t + correction a (z * circle t) - correction a z

@[simp] theorem circle_unit (t : ℝ) : ‖circle t‖=1 := Complex.norm_exp_ofReal_mul_I _
@[simp] theorem circle_zero : circle 0=1 := by simp [circle]
@[simp] theorem circle_full : circle (2*π)=1 := by simp [circle]
theorem circle_cont : Continuous circle :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
theorem circle_plus (t s : ℝ) : circle (t+s)=circle t * circle s := by
  simp only [circle,Complex.ofReal_add,add_mul,Complex.exp_add]
theorem circle_neg (t : ℝ) : circle (-t)=(circle t)⁻¹ := by
  simp only [circle,Complex.ofReal_neg,neg_mul,Complex.exp_neg]

private lemma off {a z : ℂ} (ha : ‖a‖<1) (hz : ‖z‖=1) :
    1-conj a*z ∈ Complex.slitPlane := by
  have sm : ‖-(conj a*z)‖ < 1 := by rw [norm_neg,norm_mul,Complex.norm_conj,hz,mul_one];exact ha
  simpa only [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one sm

private lemma den {a z : ℂ} (ha : ‖a‖<1) (hz : ‖z‖=1) : 1-conj a*z ≠ 0 :=
  Complex.slitPlane_ne_zero (off ha hz)

theorem width_limit {α : Type*} {l : Filter α} {A Z : α → ℂ} {T : α → ℝ}
    {a z : ℂ} {t : ℝ} (ha : ‖a‖<1) (hz : ‖z‖=1)
    (pa : Tendsto A l (𝓝 a)) (pz : Tendsto Z l (𝓝 z)) (pt : Tendsto T l (𝓝 t)) :
    Tendsto (fun n => width (A n) (Z n) (T n)) l (𝓝 (width a z t)) := by
  have lim {x : ℂ} (u : ‖x‖=1) {X : α → ℂ} (px : Tendsto X l (𝓝 x)) :
      Tendsto (fun n => correction (A n) (X n)) l (𝓝 (correction a x)) := by
    exact (Complex.continuousAt_arg (off ha u)).tendsto.comp
      (tendsto_const_nhds.sub (((continuous_star.tendsto a).comp pa).mul px)) |>.const_mul (-2)
  exact (pt.add (lim (by rw [norm_mul,hz,circle_unit,one_mul]) (pz.mul (circle_cont.tendsto t |>.comp pt)))).sub
    (lim hz pz)

private lemma cj {z : ℂ} (hz : ‖z‖=1) : z*conj z=1 := by
  rw [Complex.mul_conj',hz];norm_num
private lemma Mphase {a z : ℂ} (ha : ‖a‖<1) (hz : ‖z‖=1) :
    M a z = z * circle (correction a z) := by
  let w := 1-conj a*z
  have nz : w≠0 := den ha hz
  have r : ((‖w‖:ℝ):ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr nz
  have polar : ((‖w‖:ℝ):ℂ) * circle (Complex.arg w) = w := Complex.norm_mul_exp_arg_mul_I _
  have star (x : ℝ) : conj (circle x) = (circle x)⁻¹ := by
    have unit := cj (circle_unit x)
    exact (inv_eq_of_mul_eq_one_right unit).symm
  have cpolar := congrArg (fun x : ℂ => conj x) polar
  simp only [map_mul,Complex.conj_ofReal,star] at cpolar
  have e : z-a=z*conj w := by
    have u := cj hz
    dsimp [w]; simp only [map_sub,map_one,map_mul,starRingEnd_self_apply]
    linear_combination a * u
  rw [M,e]
  change z * conj w / w = z * circle (-2 * Complex.arg w)
  rw [show -2 * Complex.arg w = -(Complex.arg w + Complex.arg w) by ring,
    circle_neg,circle_plus]
  have en : circle (Complex.arg w) ≠ 0 := Complex.exp_ne_zero _
  calc
    z * conj w / w = z * ((‖w‖:ℂ) * (circle (Complex.arg w))⁻¹) /
        ((‖w‖:ℂ) * circle (Complex.arg w)) :=
      congrArg₂ (fun A B : ℂ => z*A/B) cpolar.symm polar.symm
    _ = _ := by field_simp

theorem width_image {a z : ℂ} (ha : ‖a‖<1) (hz : ‖z‖=1) (t : ℝ) :
    M a (z*circle t) = M a z * circle (width a z t) := by
  rw [Mphase ha (by rw [norm_mul,hz,circle_unit,one_mul]),Mphase ha hz,
    width,sub_eq_add_neg,circle_plus,circle_plus,circle_neg]
  have u : circle (correction a z) ≠ 0 := Complex.exp_ne_zero _
  field_simp

private lemma M_inj {a z w : ℂ} (ha : ‖a‖<1) (hz : ‖z‖=1) (hw : ‖w‖=1)
    (eq : M a z=M a w) : z=w := by
  have h := (div_eq_div_iff (den ha hz) (den ha hw)).mp eq
  have ne : 1 - a * conj a ≠ 0 := by
    intro q
    have e := congrArg norm (sub_eq_zero.mp q)
    rw [norm_one, norm_mul, Complex.norm_conj] at e
    nlinarith [norm_nonneg a]
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (z-w)*(1-a*conj a)=0 by linear_combination h)).resolve_right ne

private lemma no_wrap {t : ℝ} (p : 0<t) (q : t<2*π) : circle t ≠ 1 := by
  intro e
  have n := Complex.norm_exp_I_mul_ofReal_sub_one t
  rw [mul_comm Complex.I,show Complex.exp ((t:ℂ)*Complex.I) = 1 from e,sub_self,norm_zero] at n
  have sp := Real.sin_pos_of_pos_of_lt_pi (x:=t/2) (by linarith) (by linarith)
  exact (ne_of_gt (norm_pos_iff.mpr (ne_of_gt (mul_pos (by norm_num) sp)))) n.symm

/-- This quantity is the actual positive width rather than merely the
uncalibrated class modulo 2π. -/
theorem width_between {a z : ℂ} (ha : ‖a‖<1) (hz : ‖z‖=1) {t : ℝ} (p : 0<t) (q : t<2*π) :
    width a z t ∈ Ioo 0 (2*π) := by
  have c : Continuous (width a z) := continuous_iff_continuousAt.mpr fun t =>
    width_limit ha hz tendsto_const_nhds tendsto_const_nhds tendsto_id
  have z0 : width a z 0=0 := by simp [width]
  have z1 : width a z (2*π)=2*π := by simp [width]
  have no {x : ℝ} (xp : 0<x) (xq : x<2*π) (hit : circle (width a z x)=1) : False := by
    have eq := width_image ha hz x
    rw [hit,mul_one] at eq
    have eq' := M_inj ha (by rw [norm_mul,hz,circle_unit,one_mul]) hz eq
    have nz : z≠0 := norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)
    exact no_wrap xp xq (mul_left_cancel₀ nz (eq'.trans (mul_one z).symm))
  constructor
  · by_contra! h
    obtain ⟨x,⟨xt,xb⟩,eq⟩ := intermediate_value_Icc q.le c.continuousOn
      (show (0:ℝ) ∈ Icc (width a z t) (width a z (2*π)) by rw [z1];exact ⟨h,Real.two_pi_pos.le⟩)
    have ne : x≠2*π := fun e => Real.two_pi_pos.ne' (z1.symm.trans (e ▸ eq))
    apply no (p.trans_le xt) (lt_of_le_of_ne xb ne)
    rw [eq,circle_zero]
  by_contra! h
  obtain ⟨x,⟨xa,xt⟩,eq⟩ := intermediate_value_Icc p.le c.continuousOn
    (show (2*π:ℝ) ∈ Icc (width a z 0) (width a z t) by rw [z0];exact ⟨Real.two_pi_pos.le,h⟩)
  have ne : 0≠x := fun e => Real.two_pi_pos.ne (z0.symm.trans (e.symm ▸ eq))
  apply no (lt_of_le_of_ne xa ne) (xt.trans_lt q)
  rw [eq,circle_full]

#print axioms width_image
#print axioms width_limit
#print axioms width_between
end
end KiwiLean.R404.Triangular.Drive.ArcRead.Recenter

