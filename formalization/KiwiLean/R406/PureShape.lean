import KiwiLean.R406.Twins
import KiwiLean.R406.ShapeBound
import KiwiLean.R406.PeriodicStrip

/-! A symmetric analytic scaling shape with vanishing real part at the
edges of the central sector must be a pure exponential. Multiplying by
the inverse fundamental mode turns Schwarz reflection into periodicity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace Scaling
namespace Shape

variable {P : ℂ → ℂ} (S : Shape P) {a q : ℝ}

lemma scaled_inside (qp : 0 < q) {z : ℂ} (hz : z ∈ strip (π/q)) :
    (q:ℂ)*z ∈ strip π := by
  change |((q:ℂ)*z).im| < π
  rw [Complex.im_ofReal_mul,abs_mul,abs_of_pos qp,mul_comm]
  exact (lt_div_iff₀ qp).mp hz

include S

lemma scaled_bound (p : OpenGap a) (ql : 1/2 < q) (e : q*π = gap a) :
    ∃ B : ℝ, ∀ z : ℂ, |z.im| ≤ π →
      ‖Complex.exp (-z/2) * P (q*z)‖ ≤ B * exp (1/2 * |z.re|) := by
  obtain ⟨M,mp,hM⟩ := S.norm_bound p.gap_pos p.gap_lt
  have qp : 0 < q := by linarith
  have qu : q < 1 := (mul_lt_mul_iff_left₀ pi_pos).mp (by rw [e,one_mul];exact p.gap_lt)
  refine ⟨2*M,fun z hz => ?_⟩
  have m : |((q:ℂ)*z).im| ≤ gap a := by
    rw [Complex.im_ofReal_mul,abs_mul,abs_of_pos qp,←e]
    exact mul_le_mul_of_nonneg_left hz qp.le
  rw [norm_mul,Complex.norm_exp,Complex.div_ofNat_re,Complex.neg_re]
  apply (mul_le_mul_of_nonneg_left (hM _ m) (exp_pos _).le).trans
  rw [Complex.re_ofReal_mul]
  have e₁ : exp (-z.re/2) ≤ exp (1/2 * |z.re|) :=
    exp_le_exp.mpr (by linarith [neg_le_abs z.re])
  have e₂ : exp (-z.re/2 + q*z.re) ≤ exp (1/2 * |z.re|) := by
    apply exp_le_exp.mpr
    rcases le_total z.re 0 with l|l
    · nlinarith [neg_le_abs z.re,mul_nonpos_of_nonneg_of_nonpos qp.le l]
    · nlinarith [le_abs_self z.re,mul_le_mul_of_nonneg_right qu.le l]
  rw [exp_add] at e₂
  linarith [mul_le_mul_of_nonneg_left (add_le_add e₁ e₂) mp.le]

lemma scaled_period (p : OpenGap a) (qp : 0 < q) (e : q*π = gap a)
    (zero : ∀ x : ℝ, (P (slide (gap a) x)).re = 0)
    (z : ℂ) (hz : z ∈ strip (π/q)) (hz' : z + turn ∈ strip (π/q)) :
    Complex.exp (-(z+turn)/2) * P (q*(z+turn)) = Complex.exp (-z/2) * P (q*z) := by
  let w := slide (gap a) (q*z)
  have e₁ : slide (gap a) w = q*(z+turn) := by
    unfold w slide turn
    rw [←e,Complex.ofReal_mul]
    ring
  have e₂ : slide (-gap a) w = q*z := by simp [w,slide]
  have l := scaled_inside qp hz
  have r := scaled_inside qp hz'
  rw [←e₂] at l
  rw [←e₁] at r
  simp only [strip,mem_ofPred_eq,slide_im,abs_lt,gap] at l r
  have hw : |w.im| < a := abs_lt.mpr ⟨by linarith,by linarith⟩
  have h := S.anti p zero w hw
  rw [twins,e₁,e₂] at h
  rw [show -(z+turn)/2 = -z/2 + -(π*Complex.I) by unfold turn; ring,
    Complex.exp_add,Complex.exp_neg_pi_mul_I,eq_neg_of_add_eq_zero_left h]
  ring

theorem pure (p : OpenGap a) (zero : ∀ x : ℝ, (P (slide (gap a) x)).re = 0)
    (z : ℂ) (hz : z ∈ strip π) :
    P z = P 0 * Complex.exp (sectorOrder a * z) := by
  let q := gap a / π
  have e : q*π = gap a := div_mul_cancel₀ _ pi_pos.ne'
  have ql : 1/2 < q := (lt_div_iff₀ pi_pos).mpr (by linarith [p.gap_gt])
  have qp : 0 < q := by linarith
  have wide : π < π/q := (lt_div_iff₀ qp).mpr (by rw [mul_comm,e];exact p.gap_lt)
  have thin : π/q ≤ 2*π := (div_le_iff₀ qp).mpr (by nlinarith [pi_pos])
  let F (z : ℂ) := Complex.exp (-z/2) * P (q*z)
  have D : DifferentiableOn ℂ F (strip (π/q)) := by
    apply DifferentiableOn.mul
    · fun_prop
    exact S.diff.comp (differentiableOn_const _ |>.mul differentiableOn_id)
      (fun z hz => scaled_inside qp hz)
  obtain ⟨B,hB⟩ := S.scaled_bound p ql e
  have H := periodic_rigid wide thin D (S.scaled_period p qp e zero)
    (show (1:ℝ)/2 < 1 by norm_num) hB
  have Z : z / q ∈ strip (π/q) := by
    change |(z/(q:ℂ)).im| < π/q
    rw [Complex.div_ofReal_im,abs_div,abs_of_pos qp]
    exact div_lt_div_of_pos_right hz qp
  have J := H _ Z
  have eq : -(z/(q:ℂ))/2 = -(sectorOrder a * z) := by
    simp only [sectorOrder,q,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat]
    have gp := p.gap_pos
    field_simp
  have nq : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr qp.ne'
  unfold F at J
  rw [eq,Complex.exp_neg,mul_div_cancel₀ _ nq,mul_zero,neg_zero,zero_div,
    Complex.exp_zero,one_mul,mul_comm _ (P z),← div_eq_mul_inv,div_eq_iff (Complex.exp_ne_zero _)] at J
  exact J

end Shape
end Scaling
end KiwiLean.R406
