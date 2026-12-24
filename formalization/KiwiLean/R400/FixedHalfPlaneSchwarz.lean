import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise half-plane Schwarz–Pick from the actual Cayley maps

Sending the given source and target points to zero by their own
Möbius coordinates lets the unit-disk Schwarz lemma give the
curvature −1 differential estimate. No metric or covering density
is assumed in this step.
-/

namespace KiwiLean.R400.FixedHalfPlaneSchwarz

open Set Metric Complex
open scoped ComplexConjugate
noncomputable section

def toUnit (p z : ℂ) : ℂ := (z-p)/(z-conj p)
def fromUnit (p u : ℂ) : ℂ := (p-u*conj p)/(1-u)

private theorem upper_denom {p z : ℂ} (hp : 0<p.im) (hz : 0<z.im) : z-conj p ≠ 0 := by
  intro h
  have e := congrArg Complex.im (sub_eq_zero.mp h)
  rw [Complex.conj_im] at e
  linarith

private theorem in_ball_denom {u : ℂ} (hu : ‖u‖<1) : 1-u ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h,norm_one] at hu
  exact (lt_irrefl _) hu

theorem toUnit_norm_lt {p z : ℂ} (hp : 0<p.im) (hz : 0<z.im) : ‖toUnit p z‖<1 := by
  have e : ‖z-conj p‖^2-‖z-p‖^2=4*p.im*z.im := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.conj_re,Complex.conj_im]
    ring
  unfold toUnit
  rw [norm_div]
  apply (div_lt_one (norm_pos_iff.mpr (upper_denom hp hz))).2
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  linarith [mul_pos (show 0<4*p.im by positivity) hz]

theorem fromUnit_im (p u : ℂ) :
    (fromUnit p u).im=p.im*(1-‖u‖^2)/‖1-u‖^2 := by
  unfold fromUnit
  have e := RCLike.div_im (p-u*conj p) (1-u)
  simp only [RCLike.im_to_complex, RCLike.re_to_complex, RCLike.normSq_to_complex] at e
  rw [e]
  simp only [Complex.sq_norm]
  apply (sub_eq_iff_eq_add).2
  rw [← add_div]
  congr 1
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_im,Complex.mul_re,
    Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im]
  ring

theorem fromUnit_upper {p u : ℂ} (hp : 0<p.im) (hu : ‖u‖<1) : 0<(fromUnit p u).im := by
  rw [fromUnit_im p u]
  have den := norm_pos_iff.mpr (in_ball_denom hu)
  have gap := sub_pos.mpr ((pow_lt_one_iff_of_nonneg (norm_nonneg u)
    (by decide : (2:ℕ) ≠ 0)).2 hu)
  positivity

private theorem toUnit_diff {p z : ℂ} (hp : 0<p.im) (hz : 0<z.im) :
    DifferentiableAt ℂ (toUnit p) z :=
  (differentiableAt_id.sub_const _).div (differentiableAt_id.sub_const _) (upper_denom hp hz)

private theorem fromUnit_diff {p u : ℂ} (hu : ‖u‖<1) :
    DifferentiableAt ℂ (fromUnit p) u :=
  ((differentiableAt_id.mul_const _).const_sub _).div (differentiableAt_id.const_sub _) (in_ball_denom hu)

private theorem fromUnit_zero (p : ℂ) : fromUnit p 0=p := by simp [fromUnit]

private theorem toUnit_self (p : ℂ) : toUnit p p=0 := by simp [toUnit]

private theorem toUnit_deriv_self {p : ℂ} (hp : 0<p.im) :
    HasDerivAt (toUnit p) (p-conj p)⁻¹ p := by
  have den := upper_denom hp hp
  have h := ((hasDerivAt_id p).sub_const p).div ((hasDerivAt_id p).sub_const (conj p)) den
  have h' : HasDerivAt (toUnit p) _ p := h
  apply h'.congr_deriv
  simp only [id_eq,sub_self,one_mul,zero_mul,sub_zero]
  field_simp [den]

private theorem fromUnit_deriv_zero (p : ℂ) :
    HasDerivAt (fromUnit p) (p-conj p) 0 := by
  have h := (((hasDerivAt_id (0:ℂ)).mul_const (conj p)).const_sub p).div
    ((hasDerivAt_id (0:ℂ)).const_sub 1) (by norm_num)
  have h' : HasDerivAt (fromUnit p) _ 0 := h
  apply h'.congr_deriv
  simp only [id_eq,zero_mul,one_mul,sub_zero,one_pow,div_one,mul_neg,mul_one]
  ring

private theorem norm_sub_conj_eq {p : ℂ} (hp : 0<p.im) : ‖p-conj p‖=2*p.im := by
  rw [RCLike.sub_conj,norm_mul,norm_mul,RCLike.I_to_complex,RCLike.im_to_complex,Complex.norm_I,mul_one]
  change ‖(2:ℂ)‖*‖(p.im:ℂ)‖=2*p.im
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  norm_num

/-- The actual derivative form of Schwarz–Pick for every
holomorphic upper-half-plane endomorphism. -/
theorem halfPlane_deriv_norm {G : ℂ → ℂ}
    (analytic : DifferentiableOn ℂ G {u : ℂ | 0<u.im})
    (preserves : ∀ u : ℂ, 0<u.im → 0<(G u).im)
    {p : ℂ} (hp : 0<p.im) :
    ‖deriv G p‖*p.im ≤ (G p).im := by
  have hG := preserves p hp
  have upperOpen : IsOpen {u : ℂ | 0<u.im} := isOpen_lt continuous_const Complex.continuous_im
  let h : ℂ → ℂ := fun u => toUnit (G p) (G (fromUnit p u))
  have h0 : h 0=0 := by simp only [h,fromUnit_zero,toUnit_self]
  have hd : DifferentiableOn ℂ h (ball (0:ℂ) 1) := by
    intro u hu
    have uSmall : ‖u‖<1 := by simpa only [mem_ball,dist_zero_right] using hu
    have U := fromUnit_upper hp uSmall
    have a := (analytic _ U).differentiableAt (upperOpen.mem_nhds U)
    exact ((toUnit_diff hG (preserves _ U)).comp u (a.comp u (fromUnit_diff uSmall))).differentiableWithinAt
  have maps : MapsTo h (ball (0:ℂ) 1) (closedBall (h 0) 1) := by
    intro u hu
    have uSmall : ‖u‖<1 := by simpa only [mem_ball,dist_zero_right] using hu
    rw [mem_closedBall,h0,dist_zero_right]
    exact (toUnit_norm_lt hG (preserves _ (fromUnit_upper hp uSmall))).le
  have bound := Complex.norm_deriv_le_one_of_mapsTo_ball hd maps (by norm_num)
  have dG := (analytic p hp).differentiableAt (upperOpen.mem_nhds hp)
  have d₁ : HasDerivAt (fun u => G (fromUnit p u)) (deriv G p*(p-conj p)) 0 := by
    have atFrom : HasDerivAt G (deriv G p) (fromUnit p 0) := by
      rw [fromUnit_zero]
      exact dG.hasDerivAt
    exact atFrom.comp 0 (fromUnit_deriv_zero p)
  have d₂ : HasDerivAt h ((G p-conj (G p))⁻¹*(deriv G p*(p-conj p))) 0 := by
    have atImage : HasDerivAt (toUnit (G p)) (G p-conj (G p))⁻¹ (G (fromUnit p 0)) := by
      rw [fromUnit_zero]
      exact toUnit_deriv_self hG
    exact atImage.comp 0 d₁
  rw [d₂.deriv,norm_mul,norm_mul,norm_inv,norm_sub_conj_eq hp,norm_sub_conj_eq hG] at bound
  have hp' : 0<2*(G p).im := by positivity
  have e : (‖deriv G p‖*(2*p.im))/(2*(G p).im) ≤ 1 := by
    simpa only [div_eq_mul_inv,mul_comm ((2*(G p).im)⁻¹)] using bound
  have f := (div_le_one hp').1 e
  linarith

end
end KiwiLean.R400.FixedHalfPlaneSchwarz
