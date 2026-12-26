import KiwiLean.S0003.BallShellGap
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FunProp
/-! An actual angular integral on the normalized Haar surface measure.
The constant is uniform in the direction of the separation, not a
point-dependent cap probability. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Metric MeasureTheory Set
open scoped ENNReal
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [MeasurableSpace H] [BorelSpace H]

def shellCross (μ:Measure H) (β:ℕ) (e:sphere (0:H) 1) (t:ℝ):ℝ :=
  (∫θ : sphere (0:H) 1,shellValue β ‖(θ:H)+t • (e:H)‖ ∂μ.toSphere) /
     μ.toSphere.real univ

theorem actual_shell_cross_gap [Nontrivial H] (μ:Measure H) [μ.IsAddHaarMeasure] :
    ∃ c:ℝ, 0<c ∧ ∀ (β:ℕ), 0<β → ∀ (e:sphere (0:H) 1) (t:ℝ), 0≤t →
      shellCross μ β e t ≤ 1 - c*min t 1 := by
  let mass:=μ.toSphere.real univ
  let cap:ℝ:=Measure.toSphereBallBound (Module.finrank ℝ H) 1 * μ.real (ball (0:H) 1)
  have vb:0<μ.real (ball (0:H) 1):= ENNReal.toReal_pos
    (Metric.measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have pm:0<mass:=by
    dsimp [mass]
    rw [μ.toSphere_real_apply_univ]
    exact mul_pos (Nat.cast_pos.mpr Module.finrank_pos) vb
  have cp:0<cap:= mul_pos (by exact_mod_cast Measure.toSphereBallBound_pos (Module.finrank ℝ H) 1) vb
  refine ⟨cap/(4*mass),by positivity,?_⟩
  intro β bp e t tn
  let f:=fun θ:sphere (0:H) 1=>shellValue β ‖(θ:H)+t • (e:H)‖
  let s:=ball e 1
  let q:=min t 1
  have q0:0≤q:=le_min tn zero_le_one
  have hmeas:MeasurableSet s:=measurableSet_ball
  have sf:Continuous f:=by
    unfold f shellValue
    apply Continuous.inv₀ (by fun_prop)
    intro θ
    exact (pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left ..)) _).ne'
  have fi:Integrable f (μ.toSphere):=Integrable.of_bound sf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall (fun θ=>by
      change ‖shellValue β _‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_nonneg (shellValue_bounds β _).1]
      exact (shellValue_bounds β _).2))
  have si:Integrable (s.indicator (fun _=>q/4)) μ.toSphere:=(integrable_const _).indicator hmeas
  have point (θ:sphere (0:H) 1): f θ ≤ 1 - s.indicator (fun _=>q/4) θ := by
    by_cases h:θ∈s
    · rw [indicator_of_mem h]
      exact sphere_cap_loss β bp (by simpa only [Metric.mem_sphere,dist_zero_right] using θ.property)
        (by simpa only [Metric.mem_sphere,dist_zero_right] using e.property) h t tn
    · rw [indicator_of_notMem h,sub_zero]
      exact (shellValue_bounds β _).2
  have h:=integral_mono fi ((integrable_const 1).sub si) point
  have sm : cap≤μ.toSphere.real s := μ.toSphereBallBound_mul_measureReal_unitBall_le_toSphere_ball zero_lt_one e
  have eu: (∫θ,f θ ∂μ.toSphere) ≤ mass - μ.toSphere.real s*(q/4) := by
    change (∫θ,f θ ∂μ.toSphere) ≤ ∫θ,1-s.indicator (fun _=>q/4) θ ∂μ.toSphere at h
    rw [integral_sub (integrable_const 1) si,integral_const,integral_indicator_const _ hmeas] at h
    simpa only [smul_eq_mul,mul_one,mass] using h
  change (∫θ,f θ ∂μ.toSphere)/mass ≤ 1-cap/(4*mass)*q
  apply (div_le_iff₀ pm).mpr
  calc
    _ ≤ mass-cap*(q/4) := eu.trans (sub_le_sub_left (mul_le_mul_of_nonneg_right sm (by positivity)) mass)
    _ = _ := by field_simp

#print axioms actual_shell_cross_gap
end KiwiLean.S0003
