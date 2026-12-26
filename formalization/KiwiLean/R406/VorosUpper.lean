import KiwiLean.R406.VorosBranch

/-! The first branch is continuous at the upper edge and its phase there is the negative of the quantization sum. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros


theorem sin_double : 0 < sin (2*α) :=
  sin_pos_of_pos_of_lt_pi (by linarith [α_pos]) (by linarith [α_lt])

theorem upper_im {w : ℂ} (e : w.im = α) {r : ℝ} (p : 0 < r) :
    (atom α r w).im < 0 := by
  rw [atom_im,e,←two_mul]
  exact neg_neg_of_pos (mul_pos sin_double (by positivity))

theorem upper_arg {w : ℂ} (e : w.im = α) {r : ℝ} (p : 0 < r) :
    (Complex.log (atom α r w)).im = -arc (2*α) (exp w.re / r) := by
  let v := exp w.re / r
  let a := arc (2*α) v
  have b : conj (atom α r w) = 1-conj (rot (2*α)) * ↑v := by
    rw [atom_form,e,←two_mul,map_sub,map_one,map_mul,Complex.conj_ofReal]
  have h := Complex.arg_neg_iff.mpr (upper_im e p)
  have no : Complex.arg (atom α r w) ≠ π := (h.trans pi_pos).ne
  have P : 0 < ‖1-conj (rot (2*α)) * ↑v‖ := by
    rw [←b,Complex.norm_conj]
    exact norm_pos_iff.mpr (fun k => by rw [k,Complex.arg_zero] at h; exact lt_irrefl _ h)
  have A : 0 ≤ a := (arc_zero (2*α)).symm.trans_le
    ((arc_strict sin_double).monotone (by unfold v; positivity))
  have L : a ≤ π := (arcKernel sin_double).ceiling v
  have m : (↑a * Complex.I).im = a := by simp
  have B := Complex.log_exp (x:=↑a * Complex.I)
    (by rw [m]; linarith [pi_pos]) (m.trans_le L)
  have D := congrArg Complex.im B
  rw [Complex.log_im,m] at D
  have H := congrArg Complex.arg (b.trans (single_polar sin_double v))
  rw [Complex.arg_conj,ite_eq_right no,Complex.arg_real_mul _ P,D] at H
  rw [Complex.log_im,←neg_eq_iff_eq_neg]
  exact H

theorem upper_lim {E : ℕ → ℝ} (s : Solution (arc (2*α)) (π/5) E)
    {w : ℂ} (e : w.im = α) :
    Tendsto (fun z => (branch α E z).im) (𝓝 w) (𝓝 (-total (2*α) E (exp w.re))) := by
  have D := branch_diff s.pos s.sum α w (fun i => Or.inr (upper_im e (s.pos i)).ne)
  have B := Complex.hasSum_im (log_sum s.pos s.sum α w).hasSum
  have H : (branch α E w).im = -total (2*α) E (exp w.re) :=
    B.unique (((s.series sin_double (exp w.re)).hasSum.neg).congr_fun
      fun i => upper_arg e (s.pos i))
  rw [←H]
  exact (Complex.continuous_im.tendsto _).comp D.continuousAt

end Voros
end KiwiLean.R406
