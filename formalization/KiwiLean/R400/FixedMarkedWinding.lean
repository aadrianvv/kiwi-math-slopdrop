import KiwiLean.R400.FixedMarkedFactorization
import KiwiLean.R400.FixedBoundaryCrossing
import KiwiLean.R400.CircleDegreeBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Actual fixed-count windings on the comparison circle

The holomorphic units in the mark factorization have single-valued
disk logarithms. Each normalized factor 1−a/z has positive real part
on |z|=23. Consequently only the visible powers of z contribute to
monodromy: F=(f−1)/f gives +1 and F−1=−1/f gives −1, supplying the
actual unit-modulus crossing in FIXED-COUNTS.md §3, line 105.
-/

namespace KiwiLean.R400.FixedMarkedWinding

open Set Metric Complex
open FixedMarkedFactorization FixedBoundaryCrossing
noncomputable section

private def C23 (t : ℝ) : ℂ := degreeCircle 23 t

private theorem C23_norm (t : ℝ) : ‖C23 t‖=23 := by
  change ‖(23:ℂ)*Complex.exp ((t:ℂ)*Complex.I)‖=23
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  norm_num

private theorem C23_ne (t : ℝ) : C23 t ≠ 0 :=
  norm_pos_iff.mp (by rw [C23_norm]; norm_num)

private theorem C23_continuous : Continuous C23 := by unfold C23 degreeCircle; fun_prop

private theorem C23_closed : C23 (2*Real.pi) = C23 0 := by
  simp [C23, degreeCircle, Complex.ofReal_mul, Complex.exp_two_pi_mul_I]

private theorem C23_inside {R : ℝ} (large : 39 < R) (t : ℝ) :
    C23 t ∈ ball (0:ℂ) R := by
  rw [mem_ball, dist_zero_right, C23_norm]
  linarith

private def radiusLog (t : ℝ) : ℂ := Complex.log 23 + (t:ℂ)*Complex.I

private theorem radiusLog_continuous : Continuous radiusLog := by unfold radiusLog; fun_prop

private theorem radiusLog_exp (t : ℝ) : Complex.exp (radiusLog t) = C23 t := by
  unfold radiusLog
  rw [Complex.exp_add, Complex.exp_log (by norm_num : (23:ℂ) ≠ 0)]
  rfl

private def rootLog (a : ℂ) (t : ℝ) : ℂ := Complex.log (1-a/C23 t)

private theorem rootBranch {a : ℂ} (small : ‖a‖≤1) (t : ℝ) :
    1-a/C23 t ∈ Complex.slitPlane := by
  have normlt : ‖a/C23 t‖ < 1 := by
    rw [norm_div, C23_norm]
    linarith
  apply Complex.mem_slitPlane_iff.2
  left
  simp only [Complex.sub_re, Complex.one_re]
  linarith [(abs_le.1 (Complex.abs_re_le_norm (a/C23 t))).2]

private theorem rootLog_continuous {a : ℂ} (small : ‖a‖≤1) : Continuous (rootLog a) := by
  have k : Continuous (fun t => 1-a/C23 t) :=
    continuous_const.sub (continuous_const.div C23_continuous C23_ne)
  apply continuous_iff_continuousAt.2
  intro t
  exact (continuousAt_clog (rootBranch small t)).comp (f:=fun s => 1-a/C23 s) k.continuousAt

private theorem rootLog_exp {a : ℂ} (small : ‖a‖≤1) (t : ℝ) :
    Complex.exp (rootLog a t) = 1-a/C23 t :=
  Complex.exp_log (Complex.slitPlane_ne_zero (rootBranch small t))

private theorem rootLog_closed (a : ℂ) : rootLog a (2*Real.pi) = rootLog a 0 := by
  simp only [rootLog, C23_closed]

private theorem phase_times_root (t : ℝ) (a : ℂ) :
    C23 t*(1-a/C23 t) = C23 t-a := by
  field_simp [C23_ne]

/-- The two actual exponential logarithms and their signed increments. -/
theorem exists_fixed_count_logs {R : ℝ} {f : ℂ → ℂ} {a b c : ℂ}
    (marks : MarkedData R f a b c) :
    ∃ H0 H1 : ℝ → ℂ, Continuous H0 ∧ Continuous H1 ∧
      (∀ t, Complex.exp (H0 t) = transformedF f (degreeCircle 23 t)) ∧
      (∀ t, Complex.exp (H1 t) = transformedF f (degreeCircle 23 t)-1) ∧
      H0 (2*Real.pi)-H0 0 = (2*(Real.pi:ℂ))*Complex.I ∧
      H1 (2*Real.pi)-H1 0 = -(2*(Real.pi:ℂ))*Complex.I := by
  obtain ⟨U,V,uA,vA, zeroFact, oneFact⟩ := exists_mark_exponential_units marks
  let H0 : ℝ → ℂ := fun t => radiusLog t + V (C23 t) + rootLog b t + rootLog c t -
      (U (C23 t) + rootLog a t)
  let H1 : ℝ → ℂ := fun t => (Real.pi:ℂ)*Complex.I-radiusLog t -
      U (C23 t)-rootLog a t
  have uc : Continuous (fun t => U (C23 t)) := continuous_iff_continuousAt.2
    (fun t => ((uA _ (C23_inside marks.radius t)).continuousAt).comp C23_continuous.continuousAt)
  have vc : Continuous (fun t => V (C23 t)) := continuous_iff_continuousAt.2
    (fun t => ((vA _ (C23_inside marks.radius t)).continuousAt).comp C23_continuous.continuousAt)
  have hc0 : Continuous H0 :=
    (((radiusLog_continuous.add vc).add (rootLog_continuous marks.markB)).add
      (rootLog_continuous marks.markC)).sub (uc.add (rootLog_continuous marks.markA))
  have hc1 : Continuous H1 :=
    ((continuous_const.sub radiusLog_continuous).sub uc).sub (rootLog_continuous marks.markA)
  refine ⟨H0,H1,hc0,hc1,?_,?_,?_,?_⟩
  · intro t
    change Complex.exp (H0 t) = transformedF f (C23 t)
    have zIn := C23_inside marks.radius t
    have h0 : f (C23 t) = (C23 t*(1-a/C23 t))*Complex.exp (U (C23 t)) := by
      rw [phase_times_root]
      exact zeroFact _ zIn
    have h1 : f (C23 t)-1 = (C23 t*(1-b/C23 t))*(C23 t*(1-c/C23 t))*Complex.exp (V (C23 t)) := by
      rw [phase_times_root, phase_times_root]
      exact oneFact _ zIn
    unfold H0 transformedF
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_add,
      radiusLog_exp, rootLog_exp marks.markA, rootLog_exp marks.markB, rootLog_exp marks.markC, h1, h0]
    field_simp [C23_ne]
  · intro t
    change Complex.exp (H1 t) = transformedF f (C23 t)-1
    have zIn := C23_inside marks.radius t
    have fnz : f (C23 t) ≠ 0 := by
      intro h
      have hz := (marks.zeros _ zIn).1 h
      have hn := C23_norm t
      rw [hz] at hn
      linarith [marks.markA]
    have h0 : f (C23 t) = (C23 t*(1-a/C23 t))*Complex.exp (U (C23 t)) := by
      rw [phase_times_root]
      exact zeroFact _ zIn
    unfold H1 transformedF
    rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_sub, Complex.exp_pi_mul_I,
      radiusLog_exp, rootLog_exp marks.markA]
    calc
      _ = -1/f (C23 t) := by rw [h0]; simp only [div_div]; ring
      _ = _ := by field_simp; ring
  · simp only [H0,radiusLog,C23_closed,rootLog_closed,Complex.ofReal_mul,Complex.ofReal_ofNat,
      Complex.ofReal_zero, zero_mul, add_zero]
    ring
  · simp only [H1,radiusLog,C23_closed,rootLog_closed,Complex.ofReal_mul,Complex.ofReal_ofNat,
      Complex.ofReal_zero, zero_mul, add_zero]
    ring

/-- No winding data remain as a separate hypothesis for the marked F. -/
theorem exists_unit_direction_of_marked_data {R : ℝ} {f : ℂ → ℂ} {a b c : ℂ}
    (marks : MarkedData R f a b c) :
    ∃ η : ℂ, ‖η‖=1 ∧ ‖transformedF f (23*η)‖=1 := by
  obtain ⟨H0,H1,hc0,hc1,e0,e1,d0,d1⟩ := exists_fixed_count_logs marks
  exact exists_unit_direction_of_fixed_windings hc0 hc1 e0 e1 d0 d1

end
end KiwiLean.R400.FixedMarkedWinding
