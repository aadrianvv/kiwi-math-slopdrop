module

public import KiwiLean.P26a.ModTwoHomology

public section

/-!
# The two facets on a ridge

A zero-dimensional mod-two homology sphere has exactly two vertices:
each distinct pair gives a nonempty reduced cycle, and that cycle is
unique. Passing to vertex links proves the corresponding assertion
for every ridge.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Complex

variable {V : Type*} [DecidableEq V] {d : ℕ} {Δ : Complex V} {s : Finset V}

private theorem pair_cycle {v w : V} (ne : v ≠ w) :
    ({{v},{w}} : Finset (Finset V)).Nonempty ∧ Δ.Cycle 1 {{v},{w}} := by
  refine ⟨Finset.insert_nonempty _ _, ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨Δ.vertex _, Finset.card_singleton _⟩
    · obtain rfl := Finset.mem_singleton.mp ht
      exact ⟨Δ.vertex _, Finset.card_singleton _⟩
  · intro t ht
    obtain rfl := Finset.card_eq_zero.mp (show t.card = 0 by omega)
    simp [incidence, ne]

theorem SphereHomology.two_vertices (h : Δ.SphereHomology 1) :
    ∃ a b : V, a ≠ b ∧ ∀ z, z = a ∨ z = b := by
  obtain ⟨t, ht⟩ := h.many_vertices (by decide)
  obtain ⟨a, b, ne, _⟩ := Finset.card_eq_two.mp ht
  refine ⟨a, b, ne, fun z => ?_⟩
  by_cases eq : z = a
  · exact Or.inl eq
  have he := h.top.unique (pair_cycle eq) (pair_cycle ne)
  have hz : ({z} : Finset V) ∈ ({{a},{b}} : Finset (Finset V)) := by
    rw [← he]; exact Finset.mem_insert_self _ _
  simpa only [Finset.mem_insert, Finset.mem_singleton, Finset.singleton_inj] using hz

theorem HomologySphere.ridge (h : HomologySphere d Δ) (hs : Δ.face s) (hc : s.card+1=d) :
    ∃ a b : V, a ≠ b ∧ ∀ z, (z ∉ s ∧ Δ.face (insert z s)) ↔ z = a ∨ z = b := by
  classical
  induction d generalizing V with
  | zero => omega
  | succ k ih =>
    by_cases small : k = 0
    · subst k
      obtain rfl := Finset.card_eq_zero.mp (show s.card = 0 by omega)
      obtain ⟨a,b,ne,all⟩ := h.homology.two_vertices
      exact ⟨a,b,ne,fun z => ⟨fun _ => all z, fun _ => ⟨Finset.notMem_empty _, Δ.vertex _⟩⟩⟩
    obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    let t := s.subtype (Δ.Edge v)
    have image : t.image Subtype.val = s.erase v := by
      ext w
      constructor
      · intro hw
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_erase.mpr ⟨x.property.1.symm, Finset.mem_subtype.mp hx⟩
      · intro hw
        obtain ⟨ne, mem⟩ := Finset.mem_erase.mp hw
        have edge : Δ.Edge v w := ⟨ne.symm, Δ.down
          (Finset.insert_subset_iff.mpr ⟨hv, Finset.singleton_subset_iff.mpr mem⟩) hs⟩
        exact Finset.mem_image.mpr ⟨⟨w,edge⟩, Finset.mem_subtype.mpr mem, rfl⟩
    have card : t.card+1 = k := by
      rw [← Finset.card_image_of_injective t Subtype.val_injective, image,
        Finset.card_erase_of_mem hv]
      omega
    have face : (Δ.link v).face t := by
      change Δ.face (insert v (t.image Subtype.val))
      rwa [image, Finset.insert_erase hv]
    obtain ⟨a,b,ne,all⟩ := ih (h.of_vertex v) face card
    have iff (w : Δ.Neighbors v) :
        (w.val ∉ s ∧ Δ.face (insert w.val s)) ↔ w = a ∨ w = b := by
      rw [← all]
      change _ ↔ w ∉ t ∧ Δ.face (insert v ((insert w t).image Subtype.val))
      rw [Finset.image_insert, image, Finset.insert_comm, Finset.insert_erase hv,
        Finset.mem_subtype]
    refine ⟨a.val,b.val,fun e => ne (Subtype.ext e), fun z => ?_⟩
    constructor
    · rintro ⟨hn,hz⟩
      have edge : Δ.Edge v z := ⟨fun e => hn (e ▸ hv), Δ.down
        (Finset.insert_subset_iff.mpr ⟨Finset.mem_insert_of_mem hv,
          Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩) hz⟩
      exact ((iff ⟨z,edge⟩).mp ⟨hn,hz⟩).imp (congrArg Subtype.val) (congrArg Subtype.val)
    · rintro (rfl | rfl)
      · exact (iff a).mpr (Or.inl rfl)
      · exact (iff b).mpr (Or.inr rfl)

#print axioms HomologySphere.ridge

end KiwiLean.P26a.FaceRing.Complex
