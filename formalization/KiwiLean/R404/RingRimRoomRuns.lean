import KiwiLean.R404.RingRimRoomFill
/-! # A genuine conformal escape of whole hexes forbids spurious hole filling -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set KiwiLean.R404.Triangular
theorem escape_via_continuum {S V:Set Site} (dom:Domain V) (sv:S⊆V) {E:Set ℂ}
    (conn:IsPreconnected E) (free:Disjoint (wholeShadow E) S)
    {x:Site} (start:x∈wholeShadow E) (out:∃y∉V,y∈wholeShadow E) : x∉roomHull S:=by
  rintro trap
  obtain ⟨y,yo,stop⟩:=out
  have p:Walk Sᶜ x y:=(whole_shadow_walk conn start stop).mono fun _ hz=>disjoint_left.mp free hz
  apply trap
  intro R
  obtain ⟨v,q,far⟩:=dom.2.2.2 y yo R
  exact ⟨v,p.trans (q.mono (compl_subset_compl.mpr sv)),far⟩
#print axioms escape_via_continuum
end KiwiLean.R398.Arm.Transform.Stop.Peel
