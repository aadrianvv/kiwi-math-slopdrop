import KiwiLean.R400.CircleDegreeBalance
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A unit-modulus crossing from the two winding increments

FIXED-COUNTS.md §3, source line 105. If an entire closed curve stays
inside the unit circle, 1−F has a single-valued principal logarithm.
If it stays outside, 1−1/F has one, so F and F−1 have equal winding.
Both alternatives contradict the exact increments +2πi and −2πi.
-/

namespace KiwiLean.R400.FixedBoundaryCrossing

open Set Complex
noncomputable section

private theorem slit_of_norm_lt_one {z : ℂ} (small : ‖z‖<1) :
    1-z ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.2 (.inl ?_)
  simp only [Complex.sub_re, Complex.one_re]
  linarith [(abs_le.1 (Complex.abs_re_le_norm z)).2]

private theorem principal_corrector_continuous {g : ℝ → ℂ} (cont : Continuous g)
    (small : ∀ t, ‖g t‖ < 1) :
    Continuous (fun t => Complex.log (1-g t)) := by
  have near : Continuous (fun t => 1-g t) := continuous_const.sub cont
  apply continuous_iff_continuousAt.2
  intro t
  exact (continuousAt_clog (slit_of_norm_lt_one (small t))).comp
    (f := fun s : ℝ => 1-g s) near.continuousAt

/-- Genuine crossing for continuous logs of one closed curve and its
translate. A modulus strictly smaller or larger at every point
would force winding zero or equal windings, respectively. -/
theorem exists_norm_one_of_unequal_log_increments {f H0 H1 : ℝ → ℂ} {T : ℝ}
    (h0 : Continuous H0) (h1 : Continuous H1) (closed : f T = f 0)
    (exp0 : ∀ t, Complex.exp (H0 t) = f t)
    (exp1 : ∀ t, Complex.exp (H1 t) = f t-1)
    (nonzeroIncrement : H1 T-H1 0 ≠ 0) (unequal : H1 T-H1 0 ≠ H0 T-H0 0) :
    ∃ t : ℝ, ‖f t‖ = 1 := by
  by_contra! miss
  have cont : Continuous f := by
    have e : f = fun t => Complex.exp (H0 t) := funext fun t => (exp0 t).symm
    rw [e]
    exact Complex.continuous_exp.comp h0
  by_cases inside : ∃ t, ‖f t‖<1
  · obtain ⟨a, ha⟩ := inside
    have entire (b : ℝ) : ‖f b‖<1 := by
      by_contra! upper
      obtain ⟨t, _, ht⟩ := isPreconnected_univ.intermediate_value
        (mem_univ a) (mem_univ b) cont.norm.continuousOn (show (1:ℝ) ∈ Icc ‖f a‖ ‖f b‖ from ⟨ha.le, upper⟩)
      exact miss t ht
    let G : ℝ → ℂ := fun t => (Real.pi:ℂ)*Complex.I + Complex.log (1-f t)
    have gc : Continuous G := continuous_const.add (principal_corrector_continuous cont entire)
    have correct (t : ℝ) : Complex.exp (G t) = f t-1 := by
      rw [show G t = (Real.pi:ℂ)*Complex.I+Complex.log (1-f t) by rfl,
        Complex.exp_add, Complex.exp_pi_mul_I,
        Complex.exp_log (Complex.slitPlane_ne_zero (slit_of_norm_lt_one (entire t)))]
      ring
    have compare := angle_log_increment_eq h1 gc (fun t => (exp1 t).trans (correct t).symm) T
    have periodic : G T-G 0 = 0 := by simp only [G, closed, sub_self]
    exact nonzeroIncrement (compare.trans periodic)
  · push Not at inside
    have entire (t : ℝ) : 1 < ‖f t‖ := (inside t).lt_of_ne (Ne.symm (miss t))
    have nonzero (t : ℝ) : f t ≠ 0 :=
      norm_pos_iff.mp (zero_lt_one.trans (entire t))
    have inverseSmall (t : ℝ) : ‖(f t)⁻¹‖<1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ (entire t)
    let G : ℝ → ℂ := fun t => H0 t + Complex.log (1-(f t)⁻¹)
    have gc : Continuous G := h0.add
      (principal_corrector_continuous (cont.inv₀ nonzero) inverseSmall)
    have correct (t : ℝ) : Complex.exp (G t) = f t-1 := by
      rw [show G t = H0 t + Complex.log (1-(f t)⁻¹) by rfl, Complex.exp_add, exp0 t,
        Complex.exp_log (Complex.slitPlane_ne_zero (slit_of_norm_lt_one (inverseSmall t))),
        mul_sub, mul_one, mul_inv_cancel₀ (nonzero t)]
    have compare := angle_log_increment_eq h1 gc (fun t => (exp1 t).trans (correct t).symm) T
    have periodic : G T-G 0 = H0 T-H0 0 := by
      change H0 T+Complex.log (1-(f T)⁻¹) - (H0 0+Complex.log (1-(f 0)⁻¹)) = _
      rw [closed]
      ring
    exact unequal (compare.trans periodic)

/-- Exact fixed-count crossing with the original +1 and −1 winding
numbers measured by increments of actual continuous logarithms. -/
theorem exists_unit_direction_of_fixed_windings {F : ℂ → ℂ} {H0 H1 : ℝ → ℂ}
    (h0 : Continuous H0) (h1 : Continuous H1)
    (exp0 : ∀ t, Complex.exp (H0 t) = F (degreeCircle 23 t))
    (exp1 : ∀ t, Complex.exp (H1 t) = F (degreeCircle 23 t)-1)
    (increment0 : H0 (2*Real.pi)-H0 0 = (2*(Real.pi:ℂ))*Complex.I)
    (increment1 : H1 (2*Real.pi)-H1 0 = -(2*(Real.pi:ℂ))*Complex.I) :
    ∃ η : ℂ, ‖η‖=1 ∧ ‖F (23*η)‖=1 := by
  let f : ℝ → ℂ := fun t => F (degreeCircle 23 t)
  have closed : f (2*Real.pi)=f 0 := by
    simp [f, degreeCircle, Complex.ofReal_mul, Complex.exp_two_pi_mul_I]
  have diff : H1 (2*Real.pi)-H1 0 ≠ H0 (2*Real.pi)-H0 0 := by
    rw [increment0, increment1]
    intro e
    have im := congrArg Complex.im e
    simp [Complex.mul_im] at im
    linarith [Real.pi_pos]
  have nonzero : H1 (2*Real.pi)-H1 0 ≠ 0 := by
    rw [increment1]
    exact mul_ne_zero (neg_ne_zero.2 (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.2 Real.pi_ne_zero))) Complex.I_ne_zero
  obtain ⟨t, ht⟩ := exists_norm_one_of_unequal_log_increments h0 h1 closed exp0 exp1 nonzero diff
  exact ⟨Complex.exp ((t:ℂ)*Complex.I), Complex.norm_exp_ofReal_mul_I t, ht⟩

end
end KiwiLean.R400.FixedBoundaryCrossing
