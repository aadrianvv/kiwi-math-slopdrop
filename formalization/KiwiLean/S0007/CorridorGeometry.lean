import KiwiLean.S0007.CorridorGeodesics

/-! The elementary geometry behind the exceptional-edge budget in §3:
a shortest corridor has no chords, a vertex sees at most three of its
positions, and the two terminal clusters can only attach at the first
and last steps. Each conclusion is proved from actual graph geodesicity. -/
namespace KiwiLean.S0007
noncomputable section
open Finset
variable {V : Type*} {G : SimpleGraph V} {s t : V}

theorem cluster_corridor_attachments (A B : Set V) (p : G.Walk s t) (hs : s ∈ A)
    (ht : t ∈ B) (hshort : ∀ a ∈ A, ∀ b ∈ B, ∀ q : G.Walk a b, p.length ≤ q.length)
    (i : ℕ) (hi : i≤p.length) :
    (∀ a∈A, G.Adj a (p.getVert i) → i≤1) ∧
    (∀ b∈B, G.Adj b (p.getVert i) → p.length ≤ i+1) := by
  constructor
  · intro a ha he
    have h := hshort a ha t ht (.cons he (p.drop i))
    simp only [SimpleGraph.Walk.length_cons,SimpleGraph.Walk.drop_length] at h
    omega
  · intro b hb he
    have h := hshort s hs b hb ((p.take i).concat he.symm)
    simp only [SimpleGraph.Walk.length_concat,SimpleGraph.Walk.take_length] at h
    omega

#print axioms shortest_neighborhood_card
#print axioms cluster_corridor_attachments
end
end KiwiLean.S0007
