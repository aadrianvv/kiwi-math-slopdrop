import KiwiLean.R398.PeelLogAngles

/-!
# An analytic transition ratio supplies a positive boundary measure

The ratio g is F(z)/z with its removable value at zero. Its
continuous image avoids the logarithm cut. For a retained point
the old and new marks give a literal equality on the unit circle;
the small change determines the continuous angular lift uniquely.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

structure Transition (u δ : ℝ) where
  g : ℂ → ℂ
  regular : DiffContOnCl ℂ g (ball 0 1)
  slit : ∀ z ∈ closedBall (0:ℂ) 1, g z ∈ Complex.slitPlane
  center : g 0 = Complex.exp (-(δ:ℂ))
  image : ∀ t, ‖g (ray t)‖ ≤ 1
  support : ∀ t ∈ Ioc (-π) π, ‖g (ray t)‖ < 1 → |t| ≤ u
  clock : δ ≤ u^2
  tip : ℝ
  step : |tip| ≤ u

namespace Transition

variable {u δ : ℝ} (T : Transition u δ)

def logarithm : PositiveLog δ where
  H z := -Complex.log (T.g z)
  regular := by
    refine ⟨(T.regular.1.clog (fun z hz => T.slit z (ball_subset_closedBall hz))).neg,?_⟩
    exact (T.regular.2.clog (fun z hz =>
      T.slit z (by rwa [closure_ball _ one_ne_zero] at hz))).neg
  center := by
    rw [T.center,Complex.log_exp,neg_neg]
    · simp [pi_pos]
    · simp [pi_pos.le]
  nonnegative t := by
    rw [Complex.neg_re,Complex.log_re,neg_nonneg]
    exact log_nonpos (norm_nonneg _) (T.image t)

theorem ae_open : ∀ᵐ t ∂T.logarithm.measure, t ∈ Ioc (-π) π ∧ ‖T.g (ray t)‖ < 1 := by
  rw [PositiveLog.measure,ae_withDensity_iff T.logarithm.weight_cont.measurable.ennreal_ofReal]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  intro nz
  refine ⟨ht,(T.image t).lt_of_ne ?_⟩
  intro eq
  exact nz (by simp [PositiveLog.weight,logarithm,Complex.log_re,eq])

def arc : Arc u δ where
  measure := T.logarithm.measure
  finite := inferInstance
  mass := T.logarithm.mass
  support := T.ae_open.mono fun t ht => T.support t ht.1 ht.2
  clock := T.clock
  tip := T.tip
  step := T.step

def F (z : ℂ) := z*T.g z

theorem retained {a b : ℝ} (tiny : u ≤ 1/100)
    (jump : |b-a| ≤ u) (same : T.F (ray b) = ray a) :
    (T.logarithm.H (ray b)).im = b-a := by
  have fac : T.g (ray b) = ray (a-b) := by
    apply mul_left_cancel₀ (norm_ne_zero_iff.mp ((ray_unit b).trans_ne one_ne_zero))
    rw [← ray_add,show b+(a-b)=a by ring]
    exact same
  obtain ⟨l,r⟩ := abs_le.mp jump
  have bound : (((a-b:ℝ):ℂ)*Complex.I).im = a-b := by simp
  change (-Complex.log (T.g (ray b))).im = _
  rw [fac,ray_exp,Complex.log_exp,Complex.neg_im,bound]
  · ring
  · rw [bound];linarith only [r,tiny,two_le_pi]
  · rw [bound];linarith only [l,tiny,two_le_pi]

def Outside (b : ℝ) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ t ∈ Ioc (-π) π, ‖T.g (ray t)‖ < 1 → d ≤ dist (ray t) (ray b)

theorem Outside.away {L : Transition u δ} {b : ℝ} (h : L.Outside b) : L.logarithm.Away b := by
  obtain ⟨d,pos,sep⟩ := h
  exact ⟨d,pos,L.ae_open.mono fun t ht => sep t ht.1 ht.2⟩

end Transition
end
end KiwiLean.R398.Arm.Transform.Stop.Peel
