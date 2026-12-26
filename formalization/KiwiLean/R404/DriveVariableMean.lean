import KiwiLean.R404.DriveVariableTest
import KiwiLean.R404.DriveDomainMean
import KiwiLean.R404.DriveTurn

/-! Comparison in expectation, including the small rotation
needed to align a prescribed chart with a starting vertex. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "crit" => siteLaw critical

theorem VariableTest.rotate {F : ℕ → Set ℂ → ℝ} {G : Set ℂ → ℝ}
    (f : VariableTest F G) {u : ℕ → ℂ} (unit : ∀ n, ‖u n‖ = 1) (lim : Tendsto u atTop (𝓝 1)) :
    VariableTest (fun n D => F n (turnSet (u n) D)) G := by
  refine ⟨fun n D => f.unit _ _,?_⟩
  intro i hi A D kernel
  exact f.kernel i hi _ _ (kernel.rotated (fun n => unit (i n)) (lim.comp hi))

theorem VariableTest.distance {F : ℕ → Set ℂ → ℝ} {G : Set ℂ → ℝ}
    (f : VariableTest F G) (g : DomainTest G)
    {U : ℕ → Set Site} {ε : ℕ → ℝ} {K A M b : ℝ}
    (P : ∀ n, ChartPlan (U n) (ε n) K A M b)
    (dom : ∀ n, Domain (U n)) (ap : 0 ≤ A) (mp : 0 ≤ M) (bp : 0 < b)
    (large : Tendsto (fun n => radius (U n)) atTop atTop)
    (ep : ∀ n, 0 < ε n) (tiny : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => dist (domainMean (P n) G) (domainMean (P n) (F n))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e pos
  have p : 0 < e/2 := half_pos pos
  obtain ⟨E,me,cost,reg⟩ := regular_samples P dom ap mp bp large ep tiny p
  filter_upwards [cost,f.uniform g reg dom tiny large p] with n fee approx
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg dist_nonneg,dist_comm,Real.dist_eq]
  have ok (H : Set ℂ → ℝ) : Measurable (fun ω => (P n).valueAt ω H) :=
    finite_local_measurable (dom n).1 ((P n).valueAt_local H)
  exact (bounded_mean (ok (F n)) (ok G) (fun _ => f.unit _ _) (fun _ => g.unit _)
    (me n) p.le approx).trans_lt ((add_lt_add_right fee _).trans_eq (add_halves e))

#print axioms VariableTest.distance

end
end KiwiLean.R404.Triangular.Drive
