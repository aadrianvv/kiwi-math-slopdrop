import KiwiLean.R404.DriveReadLoss

/-! Use three independent fields for subadditivity of the resampling
cost. Overlap between the replaced sets is unrestricted. -/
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

def flips (A : Set Config) (U : Set Site) := errors (alt ∅ A) (alt U A)

theorem flip_meas (m : MeasurableSet A) (U : Set Site) : MeasurableSet (flips A U) := by
  have one := (refresh_preserves ∅).measurable m
  have two := (refresh_preserves U).measurable m
  exact (one.diff two).union (two.diff one)

theorem empty (ω ν : Config) : refresh ∅ ω ν = ω :=
  funext fun _ => refresh_out (notMem_empty _) _ _

theorem twice (U V : Set Site) (ω ν ξ : Config) :
    refresh (U ∪ V) ω (refresh V ν ξ) = refresh V (refresh U ω ν) ξ := by
  funext x
  by_cases q : x ∈ V
  · rw [refresh_in (show x ∈ U ∪ V from Or.inr q),refresh_in q,refresh_in q]
  rw [refresh_out q]
  by_cases p : x ∈ U
  · rw [refresh_in (show x ∈ U ∪ V from Or.inl p),refresh_out q,refresh_in p]
  rw [refresh_out (show x ∉ U ∪ V by simp [p,q]),refresh_out p]

theorem subadd (m : MeasurableSet A) (U V : Set Site) :
    loss A (U ∪ V) ≤ loss A U + loss A V := by
  let μ := pairs.prod (crit)
  let f : (Config × Config) × Config → Config × Config :=
    fun p => (p.1.1,refresh V p.1.2 p.2)
  let g : (Config × Config) × Config → Config × Config :=
    fun p => (refresh U p.1.1 p.1.2,p.2)
  have a : MeasurePreserving f μ pairs :=
    ((MeasurePreserving.id (crit)).prod (refresh_preserves V)).comp
      (measurePreserving_prodAssoc (crit) (crit) (crit))
  have b : MeasurePreserving Prod.fst μ pairs := measurePreserving_fst
  have c : MeasurePreserving g μ pairs := (refresh_preserves U).prod (MeasurePreserving.id _)
  have sub : f ⁻¹' flips A (U ∪ V) ⊆ Prod.fst ⁻¹' flips A U ∪ g ⁻¹' flips A V := by
    intro p
    simp only [flips,errors,Set.mem_union,Set.mem_sdiff,alt,mem_preimage,f,g,empty,twice]
    tauto
  change pairs.real (flips A (U ∪ V)) ≤ pairs.real (flips A U) + pairs.real (flips A V)
  rw [← a.measureReal_preimage (flip_meas m _).nullMeasurableSet,
    ← b.measureReal_preimage (flip_meas m U).nullMeasurableSet,
    ← c.measureReal_preimage (flip_meas m V).nullMeasurableSet]
  exact (measureReal_mono sub).trans (measureReal_union_le ..)

#print axioms subadd

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
