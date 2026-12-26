import KiwiLean.R404.DriveCollarPatch
import KiwiLean.R404.DriveCollarRefresh

/-! Resample the interior of a monochrome ring. Both colors then
admit formulas using only interior readings on the independent copy
and exterior readings on the original coloring. -/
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


theorem link_local (same : ∀ x ∈ V, ω x = ν x) : link V P Q ω ↔ link V P Q ν := by
  have eq : openSites ω ∩ V = openSites ν ∩ V := by
    ext x
    exact ⟨fun h => ⟨(same x h.2).symm.trans h.1,h.2⟩,
      fun h => ⟨(same x h.2).trans h.1,h.2⟩⟩
  unfold link
  rw [eq]

theorem reaches_local (same : ∀ x ∈ B, ω x = ν x) :
    reaches B P ω ↔ reaches B P ν := by
  unfold reaches
  rw [wired_local same]

theorem enters_local (same : ∀ x ∈ V, x ∉ B → ω x = ν x) :
    enters V B P (flipColors ω) ↔ enters V B P (flipColors ν) :=
  exists_congr fun _ => and_congr Iff.rfl (entrance_local same)

theorem refreshed_ring (r : Ring B V (flipColors ω)) (ν : Config) :
    Ring B V (flipColors (refresh B ω ν)) := by
  refine ⟨r.dom,r.inner,fun x h => ⟨?_,(r.edge h).2⟩⟩
  change (!refresh B ω ν x) = true
  rw [refresh_out h.1]
  exact (r.edge h).1

def white (V B P Q : Set Site) (ω ν : Config) :=
  link B P Q ν ∨ link (V \ B) P Q ω

def black (V B P Q : Set Site) (ω ν : Config) :=
  link B P Q (flipColors ν) ∨ link (V \ B) P Q (flipColors ω) ∨
    (reaches B P (flipColors ν) ∨ enters V B P (flipColors ω)) ∧
    (reaches B Q (flipColors ν) ∨ enters V B Q (flipColors ω))

theorem open_inside (r : Ring B V (flipColors ω)) :
    link V P Q (refresh B ω ν) ↔ white V B P Q ω ν := by
  have rr := refreshed_ring r ν
  have rev : refresh B ω ν = flipColors (flipColors (refresh B ω ν)) := by
    funext x;simp [flipColors]
  have no : ¬ contact V B P (refresh B ω ν) := by
    rw [rev]
    exact no_contact rr
  rw [patch rr (Or.inr rev),white,link_local (V:=B) (ν:=ν) (fun _ m => refresh_in m ω ν),
    link_local (V:=V \ B) (ν:=ω) (fun _ m => refresh_out m.2 ω ν)]
  simp [no]

theorem closed_inside (r : Ring B V (flipColors ω)) :
    link V P Q (flipColors (refresh B ω ν)) ↔ black V B P Q ω ν := by
  have rr := refreshed_ring r ν
  have i : ∀ x ∈ B, flipColors (refresh B ω ν) x = flipColors ν x :=
    fun _ m => congrArg Bool.not (refresh_in m _ _)
  have o : ∀ x ∈ V, x ∉ B → refresh B ω ν x = ω x := fun _ _ h => refresh_out h _ _
  have j : ∀ x ∈ V \ B, flipColors (refresh B ω ν) x = flipColors ω x :=
    fun _ m => congrArg Bool.not (o _ m.1 m.2)
  rw [patch rr (Or.inl rfl),black,contact_iff rr,contact_iff rr,link_local i,link_local j,
    reaches_local i,reaches_local i,enters_local o,enters_local o]

#print axioms open_inside
#print axioms closed_inside

end Collar

end Shadow

end
end KiwiLean.R404.Triangular.Drive
