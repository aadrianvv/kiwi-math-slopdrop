import KiwiLean.R412.SearchPlacementStock

/-! The fixed-host placement also supplies all output socket labels. A
covered junction becomes its particular numbered peg; any other marked
subdivision vertex keeps its own fresh identifier. No branch reads a
source vertex, embedding, private port map, or optimum. -/
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 3072
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search
variable {X V₀ E₀ : Type} {h : ℕ} {H₀ : Diagram V₀ E₀} {b : Shape h}

namespace Placement
variable (p : Placement H₀ b)
def used (y : p.Y) := ∃ v, b.skeleton.junction v ∧ p.install.vertex v = y
abbrev Fresh := {y : p.Y // ¬p.used y}

/-- A finite table fixed before seeing the input graph. -/
def mark (y : p.Y) : b.Nodes ⊕ p.Fresh :=
  if h : p.used y then .inl h.choose else .inr ⟨y,h⟩

theorem mark_joint (v : b.Nodes) (hv : b.skeleton.junction v) : p.mark (p.install.vertex v) = .inl v := by
  have hw : p.used (p.install.vertex v) := ⟨v,hv,rfl⟩
  rw [mark,dite_eq_left hw,p.install.vertex.injective hw.choose_spec.2]

theorem mark_unused (y : p.Y) (hy : ¬p.used y) : p.mark y=.inr ⟨y,hy⟩ :=
  dite_eq_right hy

def unmark : b.Nodes ⊕ p.Fresh → p.Y := Sum.elim p.install.vertex Subtype.val

theorem unmark_mark (y : p.Y) : p.unmark (p.mark y) = y := by
  by_cases a : p.used y
  · rw [mark,dite_eq_left a]; exact a.choose_spec.2
  rw [p.mark_unused y a]; rfl

def numberedSocket : p.Y ↪ b.Nodes ⊕ p.Fresh :=
  ⟨p.mark,Function.LeftInverse.injective p.unmark_mark⟩

def onSource : p.Y ↪ b.Points (X := X) ⊕ p.Fresh :=
  p.numberedSocket.trans ((Function.Embedding.inr : b.Nodes ↪ X ⊕ b.Nodes).sumMap (Function.Embedding.refl _))

def srcSocket (f : p.split.Gap) := p.onSource (X := X) ((p.split.diagram.turn p.flip).src f)
def dstSocket (f : p.split.Gap) := p.onSource (X := X) ((p.split.diagram.turn p.flip).dst f)

theorem printed_src (e : b.Cells) (he : b.skeleton.junction (b.skeleton.src e)) :
    p.srcSocket (X := X) (p.install.edge e) = .inl (.inr (b.ruledFrom e)) := by
  unfold srcSocket; rw [←p.install.src]
  change Sum.map Sum.inr id (p.mark (p.install.vertex (b.skeleton.src e))) = _
  rw [p.mark_joint _ he]; rfl

theorem printed_dst (e : b.Cells) (he : b.skeleton.junction (b.skeleton.dst e)) :
    p.dstSocket (X := X) (p.install.edge e) = .inl (.inr (b.ruledTo e)) := by
  unfold dstSocket; rw [←p.install.dst]
  change Sum.map Sum.inr id (p.mark (p.install.vertex (b.skeleton.dst e))) = _
  rw [p.mark_joint _ he]; rfl

theorem fresh_count : Fintype.card p.Fresh ≤ Fintype.card p.Y := Fintype.card_subtype_le _

end Placement

namespace Shape
variable (b : Shape h)
/-- Edge incidence at genuine junctions, excluding all original source points. -/
def junctionBit (v : b.Nodes) : Bool :=
  ((Finset.univ : Finset b.Cells).filter (fun e => b.skeleton.src e=v ∨ b.skeleton.dst e=v)).card ≥ 2

theorem junctionBit_exact (v : b.Nodes) : b.junctionBit v = true ↔ b.skeleton.junction v := by
  rw [junctionBit,decide_eq_true_eq]
  change 1 < Finset.card _ ↔ _
  rw [Finset.one_lt_card]
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨a,ha,c,hc,hne⟩; exact ⟨a,c,hne,ha,hc⟩
  rintro ⟨a,c,hne,ha,hc⟩; exact ⟨a,ha,c,hc,hne⟩

def portBit (e : b.Cells) : b.Points (X := X) → Bool
  | .inl _ => false
  | .inr v => b.junctionBit v && decide (b.skeleton.src e=v ∨ b.skeleton.dst e=v)

theorem portBit_exact (e : b.Cells) (z : b.Points (X := X)) :
    b.portBit e z = true ↔ ∃ v, b.skeleton.junction v ∧ b.skeleton.meets e v ∧ Sum.inr v=z := by
  cases z with
  | inl x => simp [portBit]
  | inr v => simp [portBit,junctionBit_exact,Diagram.meets]

#print axioms portBit_exact
#print axioms Placement.printed_src
#print axioms Placement.unmark_mark
end Shape
end KiwiLean.R412.Routing.Diagram.Search
