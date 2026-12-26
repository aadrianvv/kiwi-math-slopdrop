import KiwiLean.R406.NormalDisk
import KiwiLean.R406.RayOrders

/-! A disk parametrization of the slit plane and its logarithmic coordinates. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Metric

namespace Scaling

def strip (a : ℝ) : Set ℂ := {z | |z.im| < a}
def cayley (z : ℂ) := (1+z)/(1-z)
def slit (z : ℂ) := cayley z ^ 2
def chart (z : ℂ) := (Complex.exp (z/2) - 1) / (Complex.exp (z/2) + 1)

lemma strip_open (a : ℝ) : IsOpen (strip a) :=
  isOpen_lt Complex.continuous_im.abs continuous_const

lemma strip_convex (a : ℝ) : Convex ℝ (strip a) := by
  intro z hz w hw x y xp yp e
  have H := abs_lt.mp (show |z.im| < a from hz)
  have K := abs_lt.mp (show |w.im| < a from hw)
  change |(x • z + y • w).im| < a
  rw [Complex.add_im,Complex.smul_im,Complex.smul_im]
  exact abs_lt.mpr (convex_Ioo (-a) a H K xp yp e)

lemma cayley_den {z : ℂ} (h : z ∈ ball (0:ℂ) 1) : 1 - z ≠ 0 := by
  intro e
  rw [←sub_eq_zero.mp e] at h
  simp at h

lemma cayley_right {z : ℂ} (h : z ∈ ball (0:ℂ) 1) : 0 < (cayley z).re := by
  rw [cayley,Complex.div_re,←add_div]
  apply div_pos _ (Complex.normSq_pos.mpr (cayley_den h))
  have hr := mem_ball_zero_iff.mp h
  have H : Complex.normSq z < 1 := by rw [Complex.normSq_eq_norm_sq];nlinarith [norm_nonneg z]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.one_re,Complex.sub_re,
    Complex.add_im,Complex.one_im,Complex.sub_im] at *
  linarith

lemma slit_nonzero {g : ℂ → ℂ}
    (axis : ∀ z, g z = 0 → ∃ x : ℝ, 0 ≤ x ∧ z = x) {r : ℝ} (rp : 0 < r)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : g (-(r:ℂ)*slit z) ≠ 0 := by
  intro e
  obtain ⟨x,xp,hx⟩ := axis _ e
  have H := congrArg Complex.im hx
  have G := congrArg Complex.re hx
  simp only [neg_mul,slit,sq,Complex.neg_im,Complex.neg_re,zero_mul,add_zero,sub_zero,
    Complex.ofReal_im,Complex.ofReal_re,Complex.mul_im,Complex.mul_re] at H G
  have r := cayley_right hz
  have T : (cayley z).im = 0 := by
    have E := (mul_eq_zero.mp (neg_eq_zero.mp H)).resolve_left rp.ne'
    have M : (cayley z).re * (cayley z).im = 0 := by linarith
    exact (mul_eq_zero.mp M).resolve_left r.ne'
  rw [T,mul_zero,sub_zero] at G
  exact (neg_neg_of_pos (mul_pos rp (mul_pos r r))).not_ge (G.trans_ge xp)

lemma diff_slit : DifferentiableOn ℂ slit (ball 0 1) :=
  ((differentiableOn_const _).add differentiableOn_id |>.div
    ((differentiableOn_const _).sub differentiableOn_id) (fun _ hz => cayley_den hz)).pow 2

lemma slit_zero : slit 0 = 1 := by simp [slit,cayley]

lemma slit_bound {r : ℝ} (h : r < 1) : ∃ M : ℝ, 0 < M ∧ ∀ z ∈ ball (0:ℂ) r, ‖slit z‖ ≤ M := by
  obtain ⟨C,B⟩ := (isCompact_closedBall (0:ℂ) r).exists_bound_of_continuousOn
    (diff_slit.continuousOn.mono (closedBall_subset_ball h))
  exact ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),
    fun z hz => (B z (ball_subset_closedBall hz)).trans (le_max_right _ _)⟩

lemma chart_right {z : ℂ} (h : z ∈ strip π) : 0 < (Complex.exp (z/2)).re := by
  rw [Complex.exp_re,Complex.div_ofNat_im]
  have H := abs_lt.mp (show |z.im| < π from h)
  exact mul_pos (exp_pos _) (cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩)

lemma chart_den {z : ℂ} (h : z ∈ strip π) : Complex.exp (z/2) + 1 ≠ 0 := by
  intro e
  have E := congrArg Complex.re e
  rw [Complex.add_re,Complex.one_re,Complex.zero_re] at E
  linarith [chart_right h]

lemma chart_mem {z : ℂ} (h : z ∈ strip π) : chart z ∈ ball (0:ℂ) 1 := by
  rw [mem_ball_zero_iff,chart,norm_div,div_lt_one (norm_pos_iff.mpr (chart_den h))]
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.one_re,
    Complex.sub_re,Complex.add_im,Complex.one_im,Complex.sub_im]
  linarith [chart_right h]

lemma diff_chart : DifferentiableOn ℂ chart (strip π) := by
  have D : Differentiable ℂ (fun z : ℂ => Complex.exp (z/2)) := by fun_prop
  exact (D.sub_const _).differentiableOn.div (D.add_const _).differentiableOn
    (fun _ hz => chart_den hz)

lemma slit_chart {z : ℂ} (h : z ∈ strip π) : slit (chart z) = Complex.exp z := by
  have E : cayley (chart z) = Complex.exp (z/2) := by
    apply (div_eq_iff (cayley_den (chart_mem h))).mpr
    unfold chart
    have H := chart_den h
    field_simp
    ring
  rw [slit,E,sq,←Complex.exp_add,add_halves]

lemma chart_zero : chart 0 = 0 := by simp [chart]

end Scaling
end KiwiLean.R406
