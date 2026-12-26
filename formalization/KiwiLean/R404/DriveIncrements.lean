import KiwiLean.R404.DriveWindow
import KiwiLean.R404.DriveJoint

/-! On one lattice field, the disjoint increments of the completed
driver converge jointly to independent variance-six normal increments. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "crit" => siteLaw critical

variable {ι : Type} [Fintype ι]
    {U : ℕ → Set Site} {ε : ℕ → ℝ} {K A M b : ℝ}
    (P : ∀ n, Plan (U n) (ε n) K A M b) (fin : ∀ n, (U n).Finite)

def increments (T : ℝ) (s t : ι → ℝ) (n : ℕ) :=
  jointLaw (fun i => sample (P n) T (window (P n) (s i) (t i)))
    (fun _ => sample_measurable _ _ _ (fin n)) (fun i => t i - s i + 2*mesh (ε n)^2)

variable (ap : 0 ≤ A) (ep : ∀ n, 0 < ε n) (tiny : Tendsto (fun n => mesh (ε n)) atTop (𝓝 0))
    (T : ℝ) (s t : ι → ℝ)
    (sep : ∀ i j x, x ∈ Ico (s i) (t i) → x ∈ Ico (s j) (t j) → i = j)

include ap ep tiny sep in
theorem increments_limit (order : ∀ i, s i ≤ t i) :
    Tendsto (increments P fin T s t) atTop (𝓝 (independent (fun i => t i - s i))) := by
  let g := fun n i => window (P n) (s i) (t i)
  have pick (n : ℕ) : Sparse (P n) (g n) := by
    intro k y i j a b
    apply sep i j (P n |>.view y).state.clock
    · exact by_contra fun h => a (ite_eq_right h)
    exact by_contra fun h => b (ite_eq_right h)
  refine joint_limit _ _ _ (fun n i => window_bound (P n) T (order i))
    (fun i => sub_nonneg.mpr (order i)) ?_ ?_
  · intro i
    simpa using ((tiny.pow 2).const_mul 2).const_add (t i - s i)
  intro w
  have bound (n k : ℕ) (y : (P n).pos) :
      |∑ i, w i * g n i k y| ≤ ∑ i, |w i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (window_small _ _ _ _ _)
  have e := compensated P ap ep tiny T (fun n k y => ∑ i, w i * g n i k y)
    (Finset.sum_nonneg fun i _ => abs_nonneg (w i)) bound
  refine e.congr' (.of_forall fun n => integral_congr_ae (.of_forall fun ω => ?_))
  exact channels (P n) T (g n) (pick n) w ω

#print axioms increments_limit

end
end KiwiLean.R404.Triangular.Drive
