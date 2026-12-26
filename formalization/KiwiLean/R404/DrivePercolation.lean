import KiwiLean.R404.DriveDomainKernel

/-! The random region obtained from the full iid field has the same
Carathéodory kernel limit as the stopped reverse Loewner image. The
exceptional events have vanishing probability independent of any
coupling or choice of limiting driver. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
local notation "crit" => siteLaw critical

namespace ChartPlan
variable {U : ℕ → Set Site} {ε : ℕ → ℝ} {K A M b : ℝ}
    (P : ∀ n, ChartPlan (U n) (ε n) K A M b)

theorem percolation_limit (dom : ∀ n, Domain (U n)) (mp : 0 ≤ M) (bp : 0 < b)
    (ep : ∀ n, 0 ≤ ε n) (tiny : Tendsto ε atTop (𝓝 0))
    (large : Tendsto (fun n => radius (U n)) atTop atTop) :
    ∃ E : ℕ → Set Config, (∀ n, MeasurableSet (E n)) ∧
      Tendsto (fun n => (crit).real (E n)) atTop (𝓝 0) ∧
      ∀ (ω : ℕ → Config) {a : ℝ → ℝ} {T : ℝ}, (∀ᶠ n in atTop, ω n ∉ E n) → Continuous a →
        Tendsto (fun n => clock (P n) (ω n) (U n).ncard) atTop (𝓝 T) →
        (∀ e : ℝ, 0 < e → ∀ᶠ n in atTop, ∀ j < (U n).ncard,
          |a (clock (P n) (ω n) j) - start (P n) (ω n) j| ≤ e) →
        CoreLimit (fun n => actualCore (P n) (ω n)) (flow a T '' ball 0 1) := by
  have one (n : ℕ) : ∃ E : Set Config, MeasurableSet E ∧
      (3*ε n^(1/2:ℝ) < 1 → (crit).real E ≤ M*(ε n)^b) ∧
      ∀ ω ∉ E, clock (P n) ω (U n).ncard < log (radius (U n))/2 →
        back (P n) ω 0 (U n).ncard '' ball 0 (1-3*ε n^(1/2:ℝ)) ⊆ actualCore (P n) ω := by
    by_cases small : 3*ε n^(1/2:ℝ) < 1
    · obtain ⟨F,m,c,h⟩ := price (P n) (dom n) (ep n) small mp
      exact ⟨F,m,fun _ => c,fun ω hn early => (h ω hn early).1⟩
    exact ⟨univ,MeasurableSet.univ,fun h => (small h).elim,fun ω h => (h (mem_univ ω)).elim⟩
  choose E me bound safe using one
  refine ⟨E,me,?_,?_⟩
  · have m : Tendsto (fun n => M*(ε n)^b) atTop (𝓝 0) := by
      simpa [Real.zero_rpow bp.ne'] using
        (tiny.rpow_const (Or.inr bp.le)).const_mul M
    have r : Tendsto (fun n => 3*ε n^(1/2:ℝ)) atTop (𝓝 0) := by
      simp_rw [← Real.sqrt_eq_rpow]
      simpa using tiny.sqrt.const_mul 3
    apply squeeze_zero' (.of_forall fun _ => measureReal_nonneg) _ m
    filter_upwards [r.eventually_lt_const zero_lt_one] with n hn using bound n hn
  intro ω a T good ca target drivers
  have mesh_lim : Tendsto (fun n => mesh (ε n)) atTop (𝓝 0) := by
    simpa [mesh] using tiny.pow 10
  have lim (r : ℝ) (rs : r < 1) := conformal_limit P ω (fun n => (U n).ncard) ca mesh_lim target drivers
    (fun _ => le_rfl) rs
  exact kernel_limit P ω dom lim tiny large target
    (good.mono fun n h => safe n _ h)

end ChartPlan
#print axioms ChartPlan.percolation_limit

end
end KiwiLean.R404.Triangular.Drive
