import Mathlib.Combinatorics.SimpleGraph.Metric

/-! # Wave 22.7: convex subgraphs inherit a medico vertex

We use ordinary graph distance on a connected simple graph. The conclusion includes
uniqueness of the nearest vertex and agreement of the intrinsic and ambient medians.
-/

namespace KiwiLean.Wave22_7

variable {V : Type*} (G : SimpleGraph V)

/-- Membership in the closed geodesic interval with endpoints x and y. -/
def Between (x z y : V) : Prop := G.dist x y = G.dist x z + G.dist z y

def Convex (C : Set V) : Prop :=
  ∀ ⦃x y z⦄, x ∈ C → y ∈ C → Between G x z y → z ∈ C

def Median (r x y z : V) : Prop :=
  Between G r z x ∧ Between G r z y ∧ Between G x z y

def Medico (r : V) : Prop := ∀ x y, ∃! z, Median G r x y z

variable {G} {C : Set V}

theorem induce_dist (hc : G.Connected) (hC : Convex G C) (x y : C) :
    (G.induce C).dist x y = G.dist x y := by
  classical
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x y
  have hs (z) (hz : z ∈ p.support) : z ∈ C := by
    apply hC x.property y.property
    apply Nat.le_antisymm hc.dist_triangle
    calc
      G.dist x z + G.dist z y ≤ _ :=
        Nat.add_le_add (G.dist_le (p.takeUntil z hz)) (G.dist_le (p.dropUntil z hz))
      _ = p.length := by rw [← SimpleGraph.Walk.length_append, p.take_spec hz]
      _ = G.dist x y := hp
  let q : (G.induce C).Walk x y := p.induce C hs
  have hlen : q.length = p.length := by
    rw [← SimpleGraph.Walk.length_map (SimpleGraph.Embedding.induce C).toHom q]
    simp [q]
  refine Nat.le_antisymm ((G.induce C).dist_le q |>.trans (hlen.trans hp).le) ?_
  obtain ⟨w, hw⟩ := (show (G.induce C).Reachable x y from ⟨q⟩).exists_walk_length_eq_dist
  rw [← hw, ← SimpleGraph.Walk.length_map (SimpleGraph.Embedding.induce C).toHom w]
  exact G.dist_le _

/-- The nearest vertex is unique, gates every vertex, and inherits all rooted medians. -/
theorem convex_medico_projection (hc : G.Connected) {r : V} (hr : Medico G r)
    (hne : C.Nonempty) (hC : Convex G C) :
    ∃ g : C, (∀ x : C, G.dist r g ≤ G.dist r x) ∧
      (∀ x : C, G.dist r x ≤ G.dist r g → x = g) ∧
      (∀ x : C, Between G r g x) ∧ Medico (G.induce C) g ∧
      ∀ x y z : C, Median (G.induce C) g x y z ↔ Median G r x y z := by
  classical
  let P (n : ℕ) := ∃ x : C, G.dist r x = n
  obtain ⟨v, hv⟩ := hne
  have hex : ∃ n, P n := ⟨_, ⟨v, hv⟩, rfl⟩
  obtain ⟨g, hg⟩ := Nat.find_spec hex
  have hmin (x : C) : G.dist r g ≤ G.dist r x := by
    rw [hg]
    exact Nat.find_min' hex ⟨x, rfl⟩
  have gate (x : C) : Between G r g x := by
    obtain ⟨m, hm, _⟩ := hr g x
    have hmem := hC g.property x.property hm.2.2
    have hle := hmin ⟨m, hmem⟩
    have hsum := hm.1
    change G.dist r g = G.dist r m + G.dist m g at hsum
    change G.dist r g ≤ G.dist r m at hle
    have he : m = g := hc.dist_eq_zero_iff.mp (by omega)
    exact he ▸ hm.2.1
  have transfer (x y z : C) :
      Median (G.induce C) g x y z ↔ Median G r x y z := by
    have hx := gate x
    have hy := gate y
    have hz := gate z
    unfold Between at hx hy hz
    simp only [Median, Between, induce_dist hc hC, hx, hy, hz, Nat.add_assoc,
      Nat.add_left_cancel_iff]
  refine ⟨g, hmin, ?_, gate, ?_, transfer⟩
  · intro x h
    have hgx := gate x
    unfold Between at hgx
    exact Subtype.ext (hc.dist_eq_zero_iff.mp (show G.dist g x = 0 by omega)).symm
  · intro x y
    obtain ⟨m, hm, hu⟩ := hr x y
    let z : C := ⟨m, hC x.property y.property hm.2.2⟩
    exact ⟨z, (transfer x y z).mpr hm, fun w hw =>
      Subtype.ext (hu w ((transfer x y w).mp hw))⟩

#print axioms induce_dist
#print axioms convex_medico_projection

end KiwiLean.Wave22_7
