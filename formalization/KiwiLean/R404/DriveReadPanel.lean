import KiwiLean.R404.DriveReadUnion

/-! Refill bounds for arbitrary overlapping finite panels and arbitrary
finite unions of replacement sets on the same pair of samples. -/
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

open KiwiLean.R404.GPSRoom

variable {B : Set Config} {U : Set Site} {F : Finset Site}

theorem panel_le [Fintype ι] (J : ι → Query) (n : ℕ) (U : Set Site) :
    loss (Query.panel J n) U ≤ ∑ i, loss ((J i).vote n) U := by
  let E := fun i => flips ((J i).vote n) U
  have sub : flips (Query.panel J n) U ⊆ ⋃ i, E i := by
    intro p
    simp only [flips,errors,Set.mem_union,Set.mem_sdiff,alt,mem_preimage,Query.panel,
      mem_ofPred_eq,E,mem_iUnion]
    rintro (⟨all,no⟩|⟨all,no⟩)
    · obtain ⟨i,m⟩ := not_forall.mp no
      exact ⟨i,Or.inl ⟨all i,m⟩⟩
    obtain ⟨i,m⟩ := not_forall.mp no
    exact ⟨i,Or.inr ⟨all i,m⟩⟩
  exact (measureReal_mono sub).trans (measureReal_iUnion_fintype_le E)

theorem union_le [Fintype ι] (m : MeasurableSet A) (L : ι → Set Site) :
    loss A (⋃ i, L i) ≤ ∑ i, loss A (L i) := by
  suffices h : ∀ F : Finset ι, loss A (⋃ i ∈ F, L i) ≤ ∑ i ∈ F, loss A (L i) by
    simpa using h Finset.univ
  intro F
  induction F using Finset.induction_on with
  | empty => simp [loss,errors]
  | @insert i F e ih =>
    rw [Finset.sum_insert e,Finset.set_biUnion_insert]
    exact (subadd m _ _).trans (add_le_add le_rfl ih)

theorem finite_mean [Fintype ι] (g : ι → ℕ → ℝ) {f : ℕ → ℝ}
    (m : ∀ i, Mean (g i) 0) (pos : ∀ n, 0 ≤ f n)
    (le : ∀ n, f n ≤ ∑ i, g i n) : Mean f 0 := by
  have high : Tendsto (fun n => ∑ i, Exact.total (g i) n / n) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ
      (fun i _ => (show Tendsto (fun n => Exact.total (g i) n / n) atTop (𝓝 0) from m i))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds high
    (fun n => div_nonneg (Finset.sum_nonneg fun i _ => pos i) (by positivity)) ?_
  intro n
  change Exact.total f n / n ≤ ∑ i, Exact.total (g i) n / n
  rw [← Finset.sum_div]
  unfold Exact.total
  rw [Finset.sum_comm]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => le i) (by positivity)

#print axioms panel_le
#print axioms union_le
#print axioms finite_mean

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
