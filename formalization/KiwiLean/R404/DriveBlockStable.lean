import KiwiLean.R404.DriveBlockMacro
import KiwiLean.R404.DriveBlockMix
import KiwiLean.R404.DriveBlockFreeze

/-! Deleting macroscopic strips loses arbitrarily little information
about a panel. Conversely, observing just those strips gives
arbitrarily little information, uniformly over measurable tests. -/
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

namespace Circuit
open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)
variable {r t : ℕ} {S V : Set Site}


variable (κ : Type) [Fintype κ] [Fintype ι]

theorem off_strips (J : ι → Query) {ε : ℝ} (p : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∀ L : ℕ → κ → Set Site,
      (∀ n, Fits κ K n (L n)) →
      ∃ ν : ℕ → Config, ∀ᶠ N : ℕ in atTop,
        Exact.total (fun n => Exact.mass (errors (Query.panel J n)
          (frozen (Query.panel J n) (⋃ j, L n j) (ν n)))) N ≤ ε*N := by
  obtain ⟨K,k,q⟩ := macro_loss κ J p
  refine ⟨K,k,?_⟩
  intro L fit
  choose ν cost using fun n => freeze (Query.panel_ms J n) (⋃ j, L n j)
  refine ⟨ν,?_⟩
  filter_upwards [q] with N h
  exact (Finset.sum_le_sum (fun n _ => cost n)).trans (h L fit)

theorem on_strips (J : ι → Query) {ε : ℝ} (p : 0 < ε) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ L : ℕ → κ → Set Site,
      (∀ n, Fits κ K n (L n)) →
      ∀ B : ℕ → Set Config, (∀ n, MeasurableSet (B n)) → (∀ n, SiteLocal (⋃ j, L n j) (B n)) →
        Exact.total (fun n => |Exact.mass (Query.panel J n ∩ B n) -
          Exact.mass (Query.panel J n)*Exact.mass (B n)|) N ≤ ε*N := by
  obtain ⟨K,k,q⟩ := macro_loss κ J p
  refine ⟨K,k,?_⟩
  filter_upwards [q] with N h L fit B ms loc
  exact (Finset.sum_le_sum (fun n _ =>
    decorrelate (Query.panel_ms J n) (ms n) (loc n))).trans (h L fit)

#print axioms off_strips
#print axioms on_strips

end Circuit

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
