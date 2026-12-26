import KiwiLean.R404.DriveReadForward

/-! Combining bad averaging intervals into one sequence.
Each interval receives a new choice of observations, ignoring
the already assigned initial segment. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Disclosure

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

variable {A : Set Config} {W : Site → Set Config}

namespace Diagonal

variable {α : Type} {P : ℕ → ℕ → α → Prop} {g : ℕ → α → ℝ} {a : ℝ} {N : ℕ → ℕ}


theorem stages (inc : StrictMono N) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ ∀ j n, N j ≤ n → n < N (j+1) → k n = j+1 := by
  have large (n) : ∃ i, n < N i := ⟨n+1,(Nat.lt_succ_self _).trans_le (inc.id_le _)⟩
  let k := fun n => Nat.find (large n)
  have spec (n) : n < N (k n) := Nat.find_spec (large n)
  refine ⟨k,tendsto_atTop.2 ?_,?_⟩
  · intro j
    filter_upwards [eventually_ge_atTop (N j)] with n h
    exact (inc.lt_iff_lt.mp (h.trans_lt (spec n))).le
  intro j n lo hi
  exact le_antisymm (Nat.find_min' _ hi) (inc.lt_iff_lt.mp (lo.trans_lt (spec n)))

theorem past {f h : ℕ → ℝ} (pos : ∀ i, 0 ≤ h i) (top : ∀ i, f i ≤ 1) {u v : ℕ}
    (eq : ∀ i, u ≤ i → i < v → f i = h i) :
    Exact.total f v ≤ Exact.total h v + u := by
  let d := fun i : ℕ => if i < u then (1:ℝ) else 0
  have each (i) (m : i ∈ Finset.range v) : f i ≤ h i + d i := by
    rcases lt_or_ge i u with a|a
    · simp only [d,a,ite_true]
      linarith [pos i,top i]
    simp [d,not_lt.mpr a,eq i a (Finset.mem_range.mp m)]
  have sum : ∑ i ∈ Finset.range v, d i ≤ (u:ℝ) := by
    rw [show (∑ i ∈ Finset.range v, d i) =
        ∑ _ ∈ (Finset.range v).filter (· < u), (1:ℝ) by simp only [d,Finset.sum_filter]]
    have sub : (Finset.range v).filter (· < u) ⊆ Finset.range u :=
      fun _ m => Finset.mem_range.mpr (Finset.mem_filter.mp m).2
    simpa using Finset.sum_le_sum_of_subset_of_nonneg
      (f:=fun _ => (1:ℝ)) sub (fun _ _ _ => by norm_num)
  apply (Finset.sum_le_sum each).trans
  rw [Finset.sum_add_distrib]
  exact add_le_add le_rfl sum

#print axioms stages
#print axioms past

end Diagonal

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
