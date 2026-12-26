import KiwiLean.R404.DriveFactor

/-! The cubic remainder is uniform in the chosen frequency,
the increment of the conformal clock and the physical domain. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

def cap (L : ℝ) := 2*L + 6*L^2
def cost (L : ℝ) := (cap L)^3 + (cap L)^2

variable {L a w d u : ℝ}
theorem small_error (lp : 0 ≤ L) (ap : |a| ≤ L) (up : 0 < u) (us : u ≤ 1)
    (tiny : cap L*u ≤ 1) (tip : |w| ≤ 2*u) (dp : 0 ≤ d) (tick : d ≤ 2*u^2) :
    ‖factor a w d - (1+drift a w d)‖ ≤ cost L*u^3 := by
  let c := cap L
  have cp : 0 ≤ c := by unfold c cap; positivity
  have i : ‖Complex.I * a * w‖ ≤ 2*L*u := by
    rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    exact (mul_le_mul ap tip (abs_nonneg _) lp).trans_eq (by ring)
  have q : ‖3*(a:ℂ)^2*d‖ ≤ 6*L^2*u^2 := by
    rw [norm_mul,norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg dp]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ap 2)
      (by norm_num : (0:ℝ) ≤ 3)) tick dp (by positivity)).trans_eq (by ring)
  have ph : ‖phase a w d‖ ≤ c*u := by
    apply (norm_add_le ..).trans
    unfold c cap
    linarith only [i,q,mul_le_mul_of_nonneg_left (show u^2 ≤ u by nlinarith) (sq_nonneg L)]
  have l : ‖Complex.I * a * w‖ ≤ c*u := i.trans
    (mul_le_mul_of_nonneg_right (by unfold c cap; nlinarith) up.le)
  have r : ‖3*(a:ℂ)^2*d‖ ≤ c*u^2 := q.trans
    (mul_le_mul_of_nonneg_right (by unfold c cap; linarith) (sq_nonneg _))
  let x := phase a w d
  apply (norm_sub_le_norm_sub_add_norm_sub _ (1+x+x^2/2) _).trans
  unfold x
  rw [remainder,norm_div,norm_mul,Complex.norm_ofNat]
  have z := (cubic (ph.trans tiny)).trans (pow_le_pow_left₀ (norm_nonneg _) ph 3)
  exact (add_le_add z (div_le_div_of_nonneg_right
    (mul_le_mul r ((norm_add_le ..).trans (add_le_add ph l)) (norm_nonneg _) (by positivity))
      (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by unfold cost c;ring)

#print axioms small_error

end
end KiwiLean.R404.Triangular.Drive
