import KiwiLean.R404.DriveReadLoss

/-! Stability of the disagreement probability under a simultaneous
translation of the replacement set and the observation window. -/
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

def drag (z : Site) (U : Set Site) := (fun x => z+x) '' U

theorem drag_iff : z+x ∈ drag z U ↔ x ∈ U := by simp [drag]

theorem commute (z : Site) (U : Set Site) (ω ν : Config) :
    shiftConfig z (refresh (drag z U) ω ν) =
      refresh U (shiftConfig z ω) (shiftConfig z ν) := by
  funext i
  change refresh (drag z U) ω ν (z+i) = _
  by_cases q : i ∈ U
  · rw [refresh_in (drag_iff.mpr q),refresh_in q]
    rfl
  rw [refresh_out (mt drag_iff.mp q),refresh_out q]
  rfl

theorem translate (m : MeasurableSet A) (z : Site) (U : Set Site) :
    loss A U = loss (shiftConfig z ⁻¹' A) (drag z U) := by
  let f := shiftConfig z
  have p := measurePreserving_shiftConfig critical z
  have mp : MeasurePreserving (Prod.map f f) pairs pairs := by
    refine ⟨p.measurable.prodMap p.measurable,?_⟩
    unfold pairs f
    rw [← Measure.map_prod_map _ _ p.measurable p.measurable,p.map_eq]
  have eq (V) : Prod.map f f ⁻¹' alt V A = alt (drag z V) (f ⁻¹' A) := by
    ext y
    rcases y with ⟨ω,ν⟩
    simp only [alt,f,mem_preimage,Prod.map_apply,commute]
  have e : Prod.map f f ⁻¹' errors (alt ∅ A) (alt U A) =
      errors (alt ∅ (f ⁻¹' A)) (alt (drag z U) (f ⁻¹' A)) := by
    simp only [errors,preimage_union,preimage_sdiff,eq,show drag z ∅ = ∅ by simp [drag]]
  have one := (refresh_preserves ∅).measurable m
  have two := (refresh_preserves U).measurable m
  have ms : MeasurableSet (errors (alt ∅ A) (alt U A)) := (one.diff two).union (two.diff one)
  exact (mp.measureReal_preimage ms.nullMeasurableSet).symm.trans (congrArg pairs.real e)

theorem loss_compare (a : MeasurableSet A) (b : MeasurableSet B) (U : Set Site) :
    loss B U ≤ loss A U + 2 * Exact.mass (errors A B) := by
  have sub : errors (alt ∅ B) (alt U B) ⊆ errors (alt ∅ A) (alt U A) ∪
      (alt ∅ (errors A B) ∪ alt U (errors A B)) := by
    intro p
    simp only [errors,Set.mem_union,Set.mem_sdiff,alt,mem_preimage]
    tauto
  have eq (V) : pairs.real (alt V (errors A B)) = Exact.mass (errors A B) :=
    (refresh_preserves V).measureReal_preimage (error_meas a b).nullMeasurableSet
  rw [two_mul]
  exact (measureReal_mono sub).trans
    ((measureReal_union_le ..).trans (add_le_add le_rfl
      ((measureReal_union_le ..).trans (add_le_add (eq _).le (eq _).le))))

#print axioms translate
#print axioms loss_compare

end Disclosure

end
end KiwiLean.R404.Triangular.Drive
