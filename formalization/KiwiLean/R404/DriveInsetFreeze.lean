import KiwiLean.R404.DriveInsetGrid
import KiwiLean.R404.DriveInsetScale
import KiwiLean.R404.DriveBlockStable

/-! For each tolerance fix the margin before choosing the observation
mesh. An actual deterministic filling of all gaps then achieves that
tolerance on the original samples in arithmetic mean. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

namespace Mosaic

local notation "crit" => siteLaw critical

variable {ι : Type} {n : ℕ} {D P Q : Rect} {c x y z : Site} {ω ν : Config} {b : Bool}

namespace Inset
open White

variable {m w : ℕ}

open Disclosure Disclosure.Circuit KiwiLean.R404.GPSRoom

def paint (F : ι → Query) (n m w : ℕ) (χ : Config) :=
  frozen (Query.panel F n) (boards F n ∩ seam n m w) χ

def close (F : ι → Query) (A : ℕ → Set Config) (ε : ℝ) :=
  ∀ᶠ N : ℕ in atTop,
    Exact.total (fun n => Exact.mass (errors (Query.panel F n) (A n))) N ≤ ε*N

theorem frozen_fill [Fintype ι] (F : ι → Query) {ε : ℝ} (p : 0 < ε) :
    ∃ K : ℕ, ∀ d : ℕ, 0 < d → ∃ A : ℕ → Set Config, (∀ n, MeasurableSet (A n)) ∧
      close F A ε ∧ ∀ᶠ n in atTop,
        ∃ χ : Config, A n = paint F n (side K d n) (space K d n) χ := by
  let _ := (marks_finite F).fintype
  obtain ⟨K,k,q⟩ := off_strips (Bool × marks F) F p
  refine ⟨K,?_⟩
  intro d dp
  let L := fun n j => band F n (n/K) j ∩
    (boards F n ∩ seam n (side K d n) (space K d n))
  obtain ⟨ν,cost⟩ := q L (fun n j => ⟨j.1,j.2.val*n,fun _ e => e.1⟩)
  refine ⟨_,fun n => frozen_meas (Query.panel_ms F n) (⋃ j, L n j) (ν n),cost,?_⟩
  filter_upwards [margin K dp] with n ok
  have sm := ok.2.2.trans (Nat.div_le_div_left (by omega : K ≤ K+2) k)
  have eq : (⋃ j, L n j) = boards F n ∩ seam n (side K d n) (space K d n) := by
    refine subset_antisymm (iUnion_subset fun _ => inter_subset_right) ?_
    intro x h
    obtain ⟨j,u⟩ := mem_iUnion.mp (cover F ok.1 sm h)
    exact mem_iUnion.mpr ⟨j,u,h⟩
  exact ⟨ν n,congrArg (fun V => frozen (Query.panel F n) V (ν n)) eq⟩

#print axioms frozen_fill

end Inset

end Mosaic

end
end KiwiLean.R404.Triangular.Drive
