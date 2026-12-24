import KiwiLean.P25b.Capping
import KiwiLean.P25b.LabelledAge

/-! R408 (P25b) §1. Labelled finite subsets of a monadically NIP,
ω-categorical structure under a single automorphism. -/
namespace KiwiLean.P25b
open KiwiLean.R418 KiwiLean.P25a FirstOrder FirstOrder.Language
set_option autoImplicit false

universe u v
variable {α : Type u} {X : Type v} {r : X → X → Prop} [IsPreorder X r]

theorem Labelled.preorder (G : GroupOn α) : IsPreorder (Labelled α X) (Embeds G r) where
  refl s := ⟨1,G.one_mem,fun x => ⟨x.property,refl_of r _⟩⟩
  trans s t z p q := by
    obtain ⟨g,hg,a⟩ := p
    obtain ⟨h,hh,b⟩ := q
    refine ⟨h*g,G.mul_mem hh hg,?_⟩
    intro x
    obtain ⟨i,le⟩ := a x
    obtain ⟨j,lt⟩ := b ⟨_,i⟩
    exact ⟨j,trans_of r le lt⟩

/-- The labelled age theorem, for arbitrary label universes and countable signatures. -/
theorem labelled_wqo [Countable α] [Infinite α] {L : Language}
    [L.Structure α] [Countable L.Symbols]
    (o : ∀ n : ℕ, Finite (TupleOrbits (automorphisms L α) α n))
    (h : MonadicallyNIP L α) (wqo : WellQuasiOrdered r) :
    WellQuasiOrdered (Labelled.Embeds (automorphisms L α) r) := by
  classical
  refine labelled_of_capped ?_ o h wqo
  intro P laws fin ops Q N
  refine ⟨3 * Surgery.threshold Q N + 5,?_⟩
  intro t A V d v f
  exact Surgery.Picture.cap laws fin v f

#print axioms Labelled.preorder
#print axioms labelled_wqo
end KiwiLean.P25b
