module

public import KiwiLean.P26a.RigidityBound

public section

/-!
# Vertex count and g-numbers

A sphere on d+1 vertices would have no small missing face. This follows
directly from parity around ridges in a nonempty top cycle. We also
record the numerical conclusion in the g-number convention of §5.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing

universe u

variable {V : Type u} [DecidableEq V] [Fintype V] {Δ : Complex V} {d : ℕ}

theorem Complex.SphereHomology.vertex_bound (h : Δ.SphereHomology d) (hd : 4 ≤ d)
    (small : Δ.Small) : d+2 ≤ Fintype.card V := by
  obtain ⟨s, card⟩ := h.many_vertices (by omega)
  have lower := s.card_le_univ
  by_contra! hsmall
  have count : Fintype.card V = d+1 := by omega
  have bad : ¬ Δ.face Finset.univ := by
    intro face
    have le := h.dim _ face
    rw [Finset.card_univ, count] at le
    omega
  obtain ⟨t, _, missing⟩ := Δ.minimal bad
  obtain ⟨z, ⟨⟨a, ha⟩, chain, parity⟩, _⟩ := h.top
  have ca := (chain a ha).2
  obtain ⟨v, hv, vt⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show t.card < a.card by have := small t missing; omega)
  let family := z.filter fun b => a.erase v ⊆ b
  have first : a ∈ family := Finset.mem_filter.mpr ⟨ha, Finset.erase_subset _ _⟩
  have pos := Finset.card_pos.mpr (show family.Nonempty from ⟨a, first⟩)
  have even : family.card % 2 = 0 := parity _ (by rw [Finset.card_erase_of_mem hv]; omega)
  obtain ⟨b, hb, ne⟩ := Finset.exists_mem_ne (by omega : 1 < family.card) a
  obtain ⟨hbz, sub⟩ := Finset.mem_filter.mp hb
  obtain ⟨face, cb⟩ := chain b hbz
  have vn : v ∉ b := by
    intro mem
    apply ne.symm
    apply Finset.eq_of_subset_of_card_le _ (by omega)
    rw [← Finset.insert_erase hv]
    exact Finset.insert_subset_iff.mpr ⟨mem, sub⟩
  have eq : b = Finset.univ.erase v := by
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.subset_erase.mpr ⟨Finset.subset_univ _, vn⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      omega
  rw [eq] at face
  exact missing.1 (Δ.down (Finset.subset_erase.mpr ⟨Finset.subset_univ _, vt⟩) face)

omit [DecidableEq V] in
@[expose] def g₁ (V : Type u) [Fintype V] (d : ℕ) : ℤ := Fintype.card V - (d : ℤ) - 1

omit [DecidableEq V] in
@[expose] noncomputable def Complex.g₂ (Δ : Complex V) (d : ℕ) : ℤ :=
  Δ.edgeCount - (d : ℤ) * Fintype.card V + (d+1).choose 2

theorem g_number_bound (input : FaceRingInput.{u}) (hd : 5 ≤ d)
    (h : Complex.HomologySphere d Δ) (small : Δ.Small) :
    g₁ V d ≤ Δ.g₂ d := by
  have bound := edge_bound input hd h small
  rw [Nat.add_mul, one_mul, Nat.choose_succ_succ, Nat.choose_one_right] at bound
  change d * Fintype.card V + Fintype.card V ≤ Δ.edgeCount + (d+1 + (d+1).choose 2) at bound
  rw [g₁, Complex.g₂, ← Nat.cast_mul]
  omega

#print axioms Complex.SphereHomology.vertex_bound
#print axioms g_number_bound

end KiwiLean.P26a.FaceRing
