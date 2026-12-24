module

public import KiwiLean.P26a.VertexLinks

public section

/-!
# Reduced homology over the field with two elements

A chain over the field with two elements is determined by its support.
The index k counts vertices, so a k-chain below has geometric dimension
k-1, and the empty face gives the augmentation. The coefficient of a
face in a boundary is the parity of the number of incident cofaces in
the support. This gives a direct chain-level definition of homology
spheres without choosing orientations.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Complex

open RigidityMatrix

universe u

variable {V : Type u} [DecidableEq V] (Δ : Complex V)

@[expose] def Chain (k : ℕ) (z : Finset (Finset V)) : Prop :=
  ∀ s ∈ z, Δ.face s ∧ s.card = k

@[expose] def incidence (z : Finset (Finset V)) (t : Finset V) : ℕ :=
  (z.filter fun s => t ⊆ s).card

@[expose] def Cycle (k : ℕ) (z : Finset (Finset V)) : Prop :=
  Δ.Chain k z ∧ ∀ t : Finset V, t.card + 1 = k → incidence z t % 2 = 0

@[expose] def Boundary (k : ℕ) (z : Finset (Finset V)) : Prop :=
  ∃ b, Δ.Chain (k+1) b ∧ ∀ t : Finset V, t.card = k → (t ∈ z ↔ incidence b t % 2 = 1)

/-- Dimension at most d-1, a one-dimensional top cycle space, and
vanishing reduced homology in all lower dimensions. -/
structure SphereHomology (d : ℕ) : Prop where
  dim : ∀ t, Δ.face t → t.card ≤ d
  top : ∃! z, z.Nonempty ∧ Δ.Cycle d z
  exact : ∀ k < d, ∀ z, Δ.Cycle k z → Δ.Boundary k z

/-- All links, including the link of the empty face, have the reduced
mod-two homology of a sphere in the corresponding dimension. -/
@[expose] def HomologySphere : (d : ℕ) → {W : Type u} → [DecidableEq W] → Complex W → Prop
  | 0, _, _, Γ => Γ.SphereHomology 0
  | d+1, _, _, Γ => Γ.SphereHomology (d+1) ∧ ∀ x, HomologySphere d (Γ.link x)

variable {Δ} {d : ℕ}

theorem HomologySphere.homology (h : HomologySphere d Δ) : Δ.SphereHomology d := by
  cases d with
  | zero => rwa [HomologySphere] at h
  | succ k => rw [HomologySphere] at h; exact h.1

theorem HomologySphere.of_vertex (h : HomologySphere (d+1) Δ) (v : V) :
    HomologySphere d (Δ.link v) := by
  rw [HomologySphere] at h
  exact h.2 v

/-- A nonzero top cycle needs an additional vertex outside each
chosen facet, since each ridge lies in an even number of facets. -/
theorem SphereHomology.many_vertices (h : Δ.SphereHomology d) (hd : 0 < d) :
    ∃ s : Finset V, s.card = d+1 := by
  obtain ⟨z, ⟨⟨s, hs⟩, chain, parity⟩, _⟩ := h.top
  have card := (chain s hs).2
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (hd.trans_eq card.symm)
  let a := z.filter fun t => s.erase v ⊆ t
  have first : s ∈ a := Finset.mem_filter.mpr ⟨hs, Finset.erase_subset _ _⟩
  have pos := Finset.card_pos.mpr (show a.Nonempty from ⟨s, first⟩)
  have he : a.card % 2 = 0 := parity _ (by rw [Finset.card_erase_of_mem hv]; omega)
  obtain ⟨t, ht, ne⟩ := Finset.exists_mem_ne (by omega : 1 < a.card) s
  have nsub : ¬ t ⊆ s := by
    intro sub
    exact ne (Finset.eq_of_subset_of_card_le sub (by rw [card, (chain t (Finset.mem_filter.mp ht).1).2]))
  obtain ⟨w, _, hw⟩ := Finset.not_subset.mp nsub
  exact ⟨insert w s, by rw [Finset.card_insert_of_notMem hw, card]⟩

private theorem edge_even {s : Finset V} (hs : ∀ x ∈ s, ∀ y, Δ.Edge x y → y ∈ s)
    (e : Finset V) (he : Δ.face e) (card : e.card = 2) :
    (s.filter fun x => ({x} : Finset V) ⊆ e).card % 2 = 0 := by
  have filt : (s.filter fun x => ({x} : Finset V) ⊆ e) = s ∩ e := by
    ext x; simp
  rw [filt]
  by_cases h : (s ∩ e).Nonempty
  · obtain ⟨x, hx⟩ := h
    obtain ⟨xs, xe⟩ := Finset.mem_inter.mp hx
    have incl : e ⊆ s := by
      intro y hy
      by_cases eq : x = y
      · exact eq ▸ xs
      · exact hs x xs y ⟨eq, Δ.down
          (Finset.insert_subset_iff.mpr ⟨xe, Finset.singleton_subset_iff.mpr hy⟩) he⟩
    rw [Finset.inter_eq_right.mpr incl, card]
  · rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.card_empty]

/-- Vanishing reduced H₀ gives path connectivity by counting incidences
of a filling chain on the vertices reachable from a. -/
theorem SphereHomology.connected [Fintype V] (h : Δ.SphereHomology d) (hd : 1 < d) :
    Connected Δ.Edge := by
  classical
  intro a b
  by_contra hn
  have ne : a ≠ b := fun he => hn (he ▸ Relation.ReflTransGen.refl)
  let z : Finset (Finset V) := {{a},{b}}
  have cyc : Δ.Cycle 1 z := by
    constructor
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact ⟨Δ.vertex _, Finset.card_singleton _⟩
      · obtain rfl := Finset.mem_singleton.mp ht
        exact ⟨Δ.vertex _, Finset.card_singleton _⟩
    · intro t ht
      obtain rfl := Finset.card_eq_zero.mp (show t.card = 0 by omega)
      simp [incidence, z, ne]
  obtain ⟨edges, chain, boundary⟩ := h.exact 1 hd z cyc
  let s := Finset.univ.filter (Relation.ReflTransGen Δ.Edge a)
  have reach (x) : x ∈ s ↔ Relation.ReflTransGen Δ.Edge a x := by simp [s]
  have closed : ∀ x ∈ s, ∀ y, Δ.Edge x y → y ∈ s :=
    fun x hx y edge => (reach y).mpr (((reach x).mp hx).tail edge)
  have odd (x) (hx : x ∈ s) : incidence edges {x} % 2 = if x = a then 1 else 0 := by
    have xb : x ≠ b := fun e => hn (e ▸ (reach x).mp hx)
    have iff := boundary {x} (Finset.card_singleton x)
    simp only [z, Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj, xb, or_false] at iff
    split
    · exact iff.mp ‹x = a›
    · have hne := mt iff.mpr ‹x ≠ a›
      omega
  have one : (∑ x ∈ s, incidence edges {x}) % 2 = 1 := by
    rw [Finset.sum_nat_mod, Finset.sum_congr rfl odd]
    simp [(reach a).mpr Relation.ReflTransGen.refl]
  simp only [incidence, Finset.card_filter] at one
  rw [Finset.sum_comm, Finset.sum_nat_mod] at one
  have zero := Finset.sum_eq_zero (s := edges)
    (f := fun e => (∑ x ∈ s, if ({x} : Finset V) ⊆ e then 1 else 0) % 2) (by
      intro e he
      rw [← Finset.card_filter]
      exact edge_even closed e (chain e he).1 (chain e he).2)
  rw [zero] at one
  contradiction

#print axioms SphereHomology.many_vertices
#print axioms SphereHomology.connected

end KiwiLean.P26a.FaceRing.Complex
