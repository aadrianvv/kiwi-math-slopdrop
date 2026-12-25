import KiwiLean.R404.Dec25CorridorSeamBits

/-! A two-mesh panel needs a single fixed finite set of labels. We may
pad out every inactive gate by the empty set, even when the subtype of
admissible gates changes with the environment or the resolution. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open RimRead Set
open scoped Classical
variable {ι : Type*}

def maskedPatch (active:ι→Prop) (V:ι→Set Site) (i:ι) : Set Site :=
  if active i then V i else ∅

private theorem active_of_hit {active:ι→Prop}{V:ι→Set Site}{i:ι}{z:Site}
    (m:z∈maskedPatch active V i) : active i := by
  by_contra neg
  have e : maskedPatch active V i=∅ := ite_eq_right neg
  rw [e] at m
  exact m

private theorem extend_reach {W:Bool→Set Site}{P:Set Site}{active:ι→Prop}
    {V:ι→Set Site}{side:ι→Bool}{i:Subtype active}
    (h:Reach W P (fun i:Subtype active=>V i.val) (fun i=>side i.val) i) :
    Reach W P (maskedPatch active V) side i.val := by
  induction h with
  | @start j leg =>
    exact .start (by simpa only [maskedPatch,ite_eq_left j.property] using leg)
  | @hop j k hp opp leg ih =>
    exact .hop ih opp (by simpa only [maskedPatch,ite_eq_left j.property,ite_eq_left k.property] using leg)

private theorem restrict_reach {W:Bool→Set Site}{P:Set Site}{active:ι→Prop}
    {V:ι→Set Site}{side:ι→Bool}{i:ι} (h:Reach W P (maskedPatch active V) side i) :
    ∃ hp:active i,Reach W P (fun j:Subtype active=>V j.val) (fun j=>side j.val) ⟨i,hp⟩ := by
  induction h with
  | @start j leg =>
    have leg' := leg
    obtain ⟨_,_,_,hit,_⟩:=leg'
    have hp:=active_of_hit hit
    exact ⟨hp,.start (by simpa only [maskedPatch,ite_eq_left hp] using leg)⟩
  | @hop j k hh opp leg ih =>
    have leg' := leg
    obtain ⟨_,_,_,hit,_⟩:=leg'
    obtain ⟨hj,prev⟩:=ih
    have hk:=active_of_hit hit
    exact ⟨hk,.hop prev opp (by simpa only [maskedPatch,ite_eq_left hj,ite_eq_left hk] using leg)⟩

theorem fixed_rail_panel (W:Bool→Set Site)(P Q:Set Site)(active:ι→Prop)
    (V:ι→Set Site)(side:ι→Bool) :
    read W P Q (fun i:Subtype active=>V i.val) (fun i=>side i.val) ↔
      accepts side (bits W P Q (maskedPatch active V) side) := by
  rw [← read_bits]
  constructor
  · rintro (d|⟨j,h,w⟩)
    · exact .inl d
    · exact .inr ⟨j.val,extend_reach h,by simpa only [maskedPatch,ite_eq_left j.property] using w⟩
  · rintro (d|⟨j,h,w⟩)
    · exact .inl d
    · obtain ⟨hp,prior⟩ := restrict_reach h
      exact .inr ⟨⟨j,hp⟩,prior,by simpa only [maskedPatch,ite_eq_left hp] using w⟩

#print axioms fixed_rail_panel
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
