import KiwiLean.R404.DriveReach
import KiwiLean.R404.DriveReadout

/-! An arbitrarily small discard suffices to keep the true
terminal conformal clock uniformly bounded on the retained fields.
This step uses the physical one-arm bound, without a transform. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "crit" => siteLaw critical

theorem discount_radius {U : Set Site} {ε K A M b : ℝ} (P : ChartPlan U ε K A M b)
    (dom : Domain U) {ω : Config} (pos : 0 < radius (core U ω)) :
    radius (core U ω) / radius U ≤ P.discount ω := by
  have up := (P.sound P.first).pos
  rw [P.sites] at up
  have early := (P.toPlan.valid dom U.ncard ω).clock_le dom.1 pos
  rw [ChartPlan.discount,← log_le_log_iff (div_pos pos up) (exp_pos _),log_div pos.ne' up.ne',
    log_exp,ChartPlan.clock,time,(P.sound _).clock]
  unfold KiwiLean.R398.Arm.Transform.loss at early
  linarith only [early]

variable {U : ℕ → Set Site} {ε : ℕ → ℝ} {K A M b : ℝ}
    (P : ∀ n, ChartPlan (U n) (ε n) K A M b)

theorem positive_discount (dom : ∀ n, Domain (U n))
    (large : Tendsto (fun n => radius (U n)) atTop atTop) {η : ℝ} (p : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∃ E : ℕ → Set Config, (∀ n, MeasurableSet (E n)) ∧
      (∀ᶠ n in atTop, (crit).real (E n) ≤ η) ∧ ∀ n, ∀ ω ∉ E n, c ≤ (P n).discount ω := by
  obtain ⟨c,R,cp,rp,estimate⟩ := core_radius_tail p
  have each (n) : ∃ E : Set Config, MeasurableSet E ∧
      (R ≤ radius (U n) → (crit).real E ≤ η) ∧ ∀ ω ∉ E, c ≤ (P n).discount ω := by
    by_cases big : R ≤ radius (U n)
    · obtain ⟨E,me,small,safe⟩ := estimate _ (dom n) big
      refine ⟨E,me,fun _ => small,?_⟩
      intro ω out
      have up := rp.trans_le big
      have low := safe ω out
      exact ((le_div_iff₀ up).mpr low).trans (discount_radius (P n) (dom n)
        ((mul_pos cp up).trans_le low))
    exact ⟨univ,MeasurableSet.univ,fun h => (big h).elim,fun ω h => (h (mem_univ ω)).elim⟩
  choose E me small safe using each
  exact ⟨c,cp,E,me,(large.eventually (eventually_ge_atTop R)).mono small,safe⟩

#print axioms positive_discount

end
end KiwiLean.R404.Triangular.Drive
