import KiwiLean.R404.DriveCollarObservation
import KiwiLean.R404.RingRoughFreeSplit

/-! An exact product-space formula for the probability of a finite
panel. All first-stage and second-stage observations use their own
common configuration across all queries. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric
namespace Shadow
local notation "crit" => siteLaw critical

variable {V W B : Set Site} {ω ν : Config}

namespace Collar

variable {x y : Site}

open KiwiLean.R398 (flipColors measurable_flipColors criticalLaw_map_flip)

variable {P Q U : Set Site}


open GPSPlane.Cutoff.Moment GPSPlane.Cutoff.Moment.Seam
open GPSPlane.Cutoff.Moment.Banks GPSPlane.Cutoff.Moment.Banks.Exact RimRead

variable {ι : Type} {n : ℕ} {T : Query}

theorem price [Fintype ι] {F : ι → Query} (d : Domain U) (loc : Fits U F n) :
    Exact.mass (Query.panel F n) = ((crit).prod crit).real (splitPanel U F n) := by
  rw [← panel_iff d loc,
    (renew_preserves d.1 Uᶜ).measureReal_preimage (Query.panel_ms F n).nullMeasurableSet]
  rfl

theorem measured [Fintype ι] {F : ι → Query} (d : Domain U) (loc : Fits U F n) :
    MeasurableSet (splitPanel U F n) := by
  rw [← panel_iff d loc]
  exact (Query.panel_ms F n).preimage (renew_preserves d.1 Uᶜ).measurable

#print axioms price

end Collar

end Shadow

end
end KiwiLean.R404.Triangular.Drive
