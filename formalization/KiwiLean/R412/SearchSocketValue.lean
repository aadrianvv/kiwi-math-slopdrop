import KiwiLean.R412.SearchHostSockets

/-! Characterize the vertices actually occupied by the fixed installation.
The fresh set and symbol do not depend on the input rows or on the LP. -/
set_option autoImplicit false
set_option synthInstance.maxSize 1536
set_option maxHeartbeats 100000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.Placement
variable {X V E : Type} {H : Diagram V E} {h : ℕ} {b : Shape h} (p : Placement H b)

theorem at_joint (v : b.Nodes) (hv : b.skeleton.junction v) :
    p.onSource (X := X) (p.install.vertex v)=.inl (.inr v) := by
  change Sum.map Sum.inr id (p.mark (p.install.vertex v))=_
  rw [p.mark_joint _ hv]; rfl

theorem unused_symbol (y : p.Y) (hu : ¬p.used y) :
    p.onSource (X := X) y=.inr (⟨y,hu⟩ : p.Fresh) :=
  congrArg (Sum.map Sum.inr id) (p.mark_unused y hu)

theorem at_unused (v : b.Nodes) (hv : ¬b.skeleton.junction v) :
    ∃ z,p.onSource (X := X) (p.install.vertex v)=.inr z :=
  ⟨_,p.unused_symbol _ (fun ⟨_u,hu,he⟩ => hv (p.install.vertex.injective he ▸ hu))⟩

theorem source_vertices (x : b.Points (X := X)) :
    (∃ y,p.onSource y=.inl x) ↔ ∃ e,b.portBit e x=true := by
  constructor
  · rintro ⟨y,hy⟩
    by_cases hz : p.used y
    · obtain ⟨v,hv,rfl⟩ := hz
      have ex : Sum.inr v=x := Sum.inl.inj ((p.at_joint v hv).symm.trans hy)
      obtain ⟨e,f,ne,he,hf⟩ := hv
      exact ⟨e,(b.portBit_exact e x).mpr ⟨v,⟨e,f,ne,he,hf⟩,he,ex⟩⟩
    have H := (p.unused_symbol (X := X) y hz).symm.trans hy
    contradiction
  rintro ⟨e,he⟩
  obtain ⟨v,hv,_,rfl⟩ := (b.portBit_exact e _).mp he
  exact ⟨p.install.vertex v,p.at_joint v hv⟩

#print axioms source_vertices
#print axioms at_unused
end KiwiLean.R412.Routing.Diagram.Search.Placement
