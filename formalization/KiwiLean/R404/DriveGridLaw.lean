import KiwiLean.R404.DriveDraw

/-! Every bounded continuous function of the completed grid
increments has a limiting expectation determined only by the
mesh of the time grid and its length. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open BoundedContinuousFunction
namespace Polygon

theorem grid_limit {U : ℕ → Set Site} {K A M b q : ℝ}
    (P : ∀ n, ChartPlan (U n) (radius (U n) ^ (-q)) K A M b)
    (fin : ∀ n, (U n).Finite) (large : Tendsto (fun n => radius (U n)) atTop atTop)
    (qp : 0 < q) (ap : 0 ≤ A) {m : ℕ} {δ : ℝ} (dp : 0 < δ)
    (g : EuclideanSpace ℝ (Fin m) →ᵇ ℝ) :
    Tendsto (fun n => ∫ p, g (sampleGrid (P n) m δ p) ∂source (Fin m)) atTop
      (𝓝 (∫ x, g x ∂(independent (fun _ : Fin m => δ) : Measure _))) := by
  let s := fun i : Fin m => line δ i
  let t := fun i : Fin m => line δ (i.val+1)
  let Q := fun n => (P n).toPlan
  have ep (n) : 0 < radius (U n)^(-q) := by
    have pos := ((P n).sound (P n).first).pos
    rw [(P n).sites] at pos
    positivity
  have tiny : Tendsto (fun n => mesh (radius (U n)^(-q))) atTop (𝓝 0) := by
    simpa [mesh,Function.comp_def] using ((tendsto_rpow_neg_atTop qp).comp large).pow 10
  have mono : Monotone (line δ) := fun _ _ ij =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast ij) dp.le
  have sep (i j) (x : ℝ) (a : x ∈ Ico (s i) (t i)) (b : x ∈ Ico (s j) (t j)) : i = j := by
    have le (i j : Fin m) (l : s i ≤ x) (r : x < t j) : i.val ≤ j.val :=
      le_of_not_gt fun h => r.not_ge ((mono h).trans l)
    exact Fin.ext (le_antisymm (le i j a.1 b.2) (le j i b.1 a.2))
  have sp (i) : 0 ≤ s i := by unfold s line;positivity
  have st (i) : s i ≤ t i := mono (Nat.le_succ _)
  have tt (i) : t i ≤ line δ m := mono i.isLt
  have law := remove_padding Q fin tiny sp st tt
    (increments_limit Q fin ap ep tiny _ s t sep st)
  have eq : (fun i => t i - s i) = (fun _ : Fin m => δ) := by
    ext i
    simp [s,t,next]
  rw [eq] at law
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ law.forall_aemeasurable
    law.aemeasurable_limit).mp law g

end Polygon
#print axioms Polygon.grid_limit

end
end KiwiLean.R404.Triangular.Drive
