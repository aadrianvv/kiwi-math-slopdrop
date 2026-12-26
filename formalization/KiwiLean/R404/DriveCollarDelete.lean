import KiwiLean.R404.DriveCollarPatch

/-! Erase a monochrome ring's interior before deciding crossings.
For the color carried by the ring both terminals must be outside. For
the other color one exterior terminal is enough. -/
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


theorem trim (r : Ring B V ν) (col : ω = ν ∨ ω = flipColors ν)
    (p : Disjoint B P) (q : Disjoint B Q) :
    link V P Q ω ↔ link (V \ B) P Q ω := by
  constructor
  · rintro ⟨x,hx,y,hy,w⟩
    exact ⟨x,hx,y,hy,(r.bypass (fun m => disjoint_left.mp p m hx)
      (fun m => disjoint_left.mp q m hy) col).mp w⟩
  rintro ⟨x,hx,y,hy,w⟩
  exact ⟨x,hx,y,hy,w.mono (inter_subset_inter Subset.rfl sdiff_subset)⟩

theorem prune (r : Ring B V ν) (off : Disjoint B P ∨ Disjoint B Q) :
    link V P Q (flipColors ν) ↔ link (V \ B) P Q (flipColors ν) := by
  have miss : ¬ link B P Q (flipColors ν) := by
    rintro ⟨x,hx,y,hy,w⟩
    exact off.elim (fun h => disjoint_left.mp h w.1.2 hx)
      (fun h => disjoint_left.mp h w.target_mem.2 hy)
  rw [patch r (Or.inr rfl)]
  simp [miss,no_contact r]

theorem delete_open (d : Domain U) (loc : U ⊆ V ∨ Disjoint U V)
    (off : Disjoint U P ∨ Disjoint U Q) :
    link V P Q ω ↔ link (V \ core U ω) P Q ω := by
  rcases loc with sub|away
  · by_cases ne : (core U ω).Nonempty
    · have h := prune (P:=P) (Q:=Q) ((ring d ne).extend sub) (off.imp
        (fun m => m.mono_left (core_subset _ _)) (fun m => m.mono_left (core_subset _ _)))
      have eq : flipColors (flipColors ω) = ω := by funext x;simp [flipColors]
      rwa [eq] at h
    rw [Set.not_nonempty_iff_eq_empty.mp ne,sdiff_empty]
  rw [show V \ core U ω = V from Subset.antisymm sdiff_subset (fun _ m => ⟨m,fun h =>
    disjoint_left.mp away (core_subset _ _ h) m⟩)]

theorem delete_closed (d : Domain U) (loc : U ⊆ V ∨ Disjoint U V)
    (p : Disjoint U P) (q : Disjoint U Q) :
    link V P Q (flipColors ω) ↔ link (V \ core U ω) P Q (flipColors ω) := by
  rcases loc with sub|away
  · by_cases ne : (core U ω).Nonempty
    · exact trim ((ring d ne).extend sub) (Or.inl rfl)
        (p.mono_left (core_subset _ _)) (q.mono_left (core_subset _ _))
    rw [Set.not_nonempty_iff_eq_empty.mp ne,sdiff_empty]
  rw [show V \ core U ω = V from Subset.antisymm sdiff_subset (fun _ m => ⟨m,fun h =>
    disjoint_left.mp away (core_subset _ _ h) m⟩)]

#print axioms delete_open
#print axioms delete_closed

end Collar

end Shadow

end
end KiwiLean.R404.Triangular.Drive
