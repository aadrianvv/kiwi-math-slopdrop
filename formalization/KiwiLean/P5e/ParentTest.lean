import KiwiLean.P5e.VisitTail
import KiwiLean.P5e.SegmentTest

/-! The two planar tests at the exact thresholds required by the
lineage argument. The tolerance may be chosen after the radix R. -/
namespace KiwiLean.P5e
open Filter Real MeasureTheory Visits
noncomputable section

def badParent (R : ℕ) (ε : ℝ) (x : ℝ → Plane) : Prop :=
  (∃ p : Plane, √(R:ℝ)/10 < ((occupied R p x).card:ℝ)) ∨
    segmentTest (1/(2*(R:ℝ))) ε x

theorem polylog_small (C : ℝ) (hc : 0 ≤ C) :
    ∀ᶠ R : ℕ in atTop, C * (1+log (R:ℝ))^2 ≤ √(R:ℝ)/10 := by
  have ht : Tendsto (fun R : ℕ ↦ log (R:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (2*(540*C+1))),
    eventually_gt_atTop 0] with R hR hp
  let t := log (R:ℝ)/2
  have hu : 540*C+1 ≤ t := by unfold t; linarith
  have hv : 1 ≤ t := by linarith
  have hh : 1 + log (R:ℝ) ≤ 3*t := by unfold t at *; linarith
  have he : exp t = √(R:ℝ) := by
    have hg : (exp t)^2 = (R:ℝ) := by
      rw [sq,← exp_add,show t+t = log (R:ℝ) by unfold t; ring,exp_log (by positivity)]
    exact (sqrt_sq (exp_pos t).le).symm.trans (congrArg Real.sqrt hg)
  have hl := pow_div_factorial_le_exp t (show 0 ≤ t by linarith) 3
  rw [he] at hl
  norm_num [Nat.factorial] at hl
  have hn := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (show 0 ≤ 1+log (R:ℝ) by linarith) hh 2) hc
  linarith only [hn,hl,mul_le_mul_of_nonneg_right hu (sq_nonneg t),sq_nonneg t]

theorem half_budget :
    ∀ᶠ R : ℕ in atTop, (4*exp 1+1)/(R:ℝ)^41 ≤
      (1/(4*((R^2:ℕ):ℝ)))^20/2 := by
  have ht : Tendsto (fun R : ℕ ↦ (R:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (2*4^20*(4*exp 1+1))),
    eventually_gt_atTop 0] with R hR hp
  rw [Nat.cast_pow,div_pow,one_pow,mul_pow,← pow_mul]
  field_simp
  rw [show 2*20 = (40:ℕ) by decide,show (R:ℝ)^41 = (R:ℝ)*(R:ℝ)^40 by ring]
  exact le_trans (le_of_eq (show (4:ℝ)^20*(4*exp 1+1)*(R:ℝ)^40*2 =
    2*4^20*(4*exp 1+1)*(R:ℝ)^40 by ring))
    (mul_le_mul_of_nonneg_right hR (by positivity))

theorem PlanarLaw.parent_small {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ → Plane} (H : PlanarLaw X μ) :
    ∀ᶠ R : ℕ in atTop, ∃ ε : ℝ, 0 < ε ∧ μ.real {ω | badParent R ε (X ω)} ≤
      (1/(4*((R^2:ℕ):ℝ)))^20 := by
  have hc : 0 ≤ coefficient 41 := by
    have := drop_pos
    unfold coefficient
    positivity
  filter_upwards [half_budget,polylog_small _ hc,eventually_gt_atTop 0] with R hR hu hp
  let p := (1/(4*((R^2:ℕ):ℝ)))^20
  obtain ⟨ε,hε,he⟩ := H.segment_small (show 0 < 1/(2*(R:ℝ)) by positivity)
    (show 0 < p/2 by unfold p; positivity)
  have hv : μ.real {ω | ∃ z, √(R:ℝ)/10 < ((occupied R z (X ω)).card:ℝ)} ≤ p/2 := by
    refine (measureReal_mono ?_ (measure_ne_top μ _)).trans
      ((square_visits H (show 1 ≤ 41 by decide) hp).trans hR)
    rintro ω ⟨z,hz⟩
    exact ⟨z,hu.trans_lt hz⟩
  refine ⟨ε,hε,?_⟩
  rw [show {ω | badParent R ε (X ω)} =
      {ω | ∃ z, √(R:ℝ)/10 < ((occupied R z (X ω)).card:ℝ)} ∪
      {ω | segmentTest (1/(2*(R:ℝ))) ε (X ω)} from rfl]
  exact (measureReal_union_le _ _).trans ((add_le_add hv (he ε le_rfl).le).trans_eq
    (add_halves p))

#print axioms PlanarLaw.parent_small
end
end KiwiLean.P5e