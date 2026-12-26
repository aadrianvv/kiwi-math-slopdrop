import KiwiLean.R406.WideLine

/-! Translate the two bounds on the boundary of the rectangle into one interior estimate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Wide


namespace Frame
variable {ρ C K : ℝ} (P : Frame ρ C K) {g : ℂ → ℂ} {r L : ℝ}

theorem vertical (lp : 0 < L)
    (cap : ∀ z : ℂ, ‖z‖ ≤ exp 1 → ‖g (r*z)‖ ≤ exp (K*L))
    (z : ℂ) (hx : |z.re| = 1) (hy : |z.im| ≤ P.b) :
    mass (values g r) z ≤ exp (L*(roof (C*cos (ρ*π)) P.B P.D z.re z.im - P.ε)) := by
  have B (w : ℂ) (e : w.re = z.re) : ‖values g r w‖ ≤ exp (K*L) := by
    refine cap _ ?_
    rw [Complex.norm_exp,e]
    exact exp_le_exp.mpr ((le_abs_self _).trans_eq hx)
  have a := mul_le_mul (B z rfl) (B (conj z) (Complex.conj_re _)) (norm_nonneg _) (exp_pos _).le
  rw [←Real.exp_add] at a
  exact a.trans (exp_le_exp.mpr (by nlinarith [P.side z.re z.im hx hy]))

theorem horizontal (axis : ∀ z, g z = 0 → ∃ t : ℝ, 0 ≤ t ∧ z = t)
    (rp : 0 < r) (lp : 0 < L)
    (a : ∀ x : ℝ, |x| ≤ 1 → data g r L (shift (line P.b x)) ≤
      roof (C*cos (ρ*π)) P.B P.D x P.b - P.ε)
    (z : ℂ) (hx : |z.re| ≤ 1) (hy : |z.im| = P.b) :
    mass (values g r) z ≤ exp (L*(roof (C*cos (ρ*π)) P.B P.D z.re z.im - P.ε)) := by
  have H := (mass_iff axis rp lp (line_mem P.bp P.bl z.re) _).mpr (a z.re hx)
  have e : z.im ^ 2 = P.b ^ 2 := by rw [←sq_abs,hy]
  unfold roof at H ⊢
  rw [e]
  rcases le_total z.im 0 with l|l
  · have u : line P.b z.re = z := by
      rw [abs_of_nonpos l] at hy
      exact Complex.ext (line_re _ _) (by rw [line_im];linarith)
    rwa [u] at H
  have u : line P.b z.re = conj z := by
    rw [abs_of_nonneg l] at hy
    exact Complex.ext (line_re _ _) (by rw [line_im,Complex.conj_im,hy])
  rwa [u,mass_conj] at H

end Frame
end Wide
end KiwiLean.R406
