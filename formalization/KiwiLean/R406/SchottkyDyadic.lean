import KiwiLean.R406.SchottkyAnchor

/-! A fixed power of the distance absorbs the cost of dyadically approaching the cut. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

namespace Schottky


def fee := 1+3*Real.exp (price 1 2)

theorem half_price {r : ℝ} (p : 0 < r) : price r (2*r) = price 1 2 := by
  unfold price
  rw [show (2*r+r)/2-r = r/2 by ring]
  field_simp
  ring

theorem Cut.double {g : ℂ → ℂ} (h : Cut g) {z : ℂ}
    (x : |z.re| ≤ 1) (y : 0 < |z.im|) (v : |z.im| < 1/2) :
    size (g z) ≤ fee * size (g (z + anchor z.im)) := by
  let w := z + anchor z.im
  have b : |w.im| = 2*|z.im| := by
    unfold w
    rw [add_im,anchor_im,←two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have l : ‖w‖ + |w.im| ≤ 4 := by
    have e : w.re = z.re := by simp [w]
    have hb := norm_le_abs_re_add_abs_im w
    rw [e,b] at hb
    linarith
  have r : ‖z-w‖ ≤ |z.im| := by simp [w]
  have bt := h.compare y (by rw [b];linarith) l r
  rwa [b,half_price y] at bt

theorem Cut.dyadic {g : ℂ → ℂ} (h : Cut g) {n : ℕ} (p : fee ≤ 2^n)
    {z : ℂ} (x : |z.re| ≤ 1) (y : 0 < |z.im|) (v : |z.im| ≤ 1) :
    size (g z) * |z.im|^n ≤ toll * posts g := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1/|z.im|) (show (1:ℝ)<2 by norm_num)
  rw [div_lt_iff₀ y] at hm
  induction m generalizing z with
  | zero => rw [pow_zero,one_mul] at hm; exact False.elim (hm.not_ge v)
  | succ m ih =>
    by_cases q : 1/2 ≤ |z.im|
    · exact (mul_le_of_le_one_right (by unfold size;positivity)
        (pow_le_one₀ y.le v)).trans (h.anchor_bound x q v)
    let w := z + anchor z.im
    have e : |w.im| = 2*|z.im| := by
      unfold w
      rw [add_im,anchor_im,←two_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have u := ih (z:=w) (by simpa [w] using x) (by rw [e];positivity) (by rw [e];linarith)
      (by rw [e,←mul_assoc,←pow_succ];exact hm)
    apply le_trans _ u
    rw [e,mul_pow,←mul_assoc,mul_comm (size (g w))]
    exact mul_le_mul_of_nonneg_right ((h.double x y (lt_of_not_ge q)).trans
      (mul_le_mul_of_nonneg_right p (by unfold size;positivity))) (by positivity)

end Schottky
end KiwiLean.R406
