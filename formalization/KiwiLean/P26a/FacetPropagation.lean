module

public import KiwiLean.P26a.Ridges

public section

/-!
# Propagation across facets

A property of facets that is preserved across every ridge cuts out a
top cycle over the field with two elements. If it holds on any facet,
uniqueness of the nonempty top cycle forces it on all facets.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Complex

variable {V : Type*} [DecidableEq V] [Fintype V] {d : ℕ} {Δ : Complex V}

@[expose] def ClosedAcross (Δ : Complex V) (d : ℕ) (P : Finset V → Prop) : Prop :=
  ∀ r, Δ.face r → r.card+1=d → ∀ a b, a ≠ b →
    (∀ z, (z ∉ r ∧ Δ.face (insert z r)) ↔ z = a ∨ z = b) →
      P (insert a r) → P (insert b r)

omit [Fintype V] in
private theorem extend_by_one {s r : Finset V} (sub : r ⊆ s) (hc : r.card+1 = s.card) :
    ∃ z, z ∉ r ∧ s = insert z r := by
  obtain ⟨z, zs, zr⟩ := Finset.exists_mem_notMem_of_card_lt_card (show r.card < s.card by omega)
  exact ⟨z,zr,(Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr ⟨zs,sub⟩)
    (by rw [Finset.card_insert_of_notMem zr, hc])).symm⟩

private theorem property_cycle (h : HomologySphere d Δ) {P : Finset V → Prop}
    (closed : Δ.ClosedAcross d P) :
    ∃ z, Δ.Cycle d z ∧ ∀ s, s ∈ z ↔ Δ.face s ∧ s.card = d ∧ P s := by
  classical
  let z := Finset.univ.filter fun s => Δ.face s ∧ s.card = d ∧ P s
  have mem (s) : s ∈ z ↔ Δ.face s ∧ s.card = d ∧ P s := by simp [z]
  refine ⟨z, ⟨fun s hs => ⟨((mem s).mp hs).1, ((mem s).mp hs).2.1⟩, ?_⟩, mem⟩
  intro r card
  unfold incidence
  let t := z.filter fun s => r ⊆ s
  change t.card % 2 = 0
  by_cases empty : t = ∅
  · rw [empty, Finset.card_empty]
  obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  obtain ⟨sz, sub⟩ := Finset.mem_filter.mp hs
  obtain ⟨face, hc, hp⟩ := (mem s).mp sz
  have fr := Δ.down sub face
  obtain ⟨a,b,ne,all⟩ := h.ridge fr card
  have ha := (all a).mpr (Or.inl rfl)
  have hb := (all b).mpr (Or.inr rfl)
  have swap (w) : (w ∉ r ∧ Δ.face (insert w r)) ↔ w = b ∨ w = a := (all w).trans or_comm
  have pair (u : Finset V) (hu : u ∈ t) : u = insert a r ∨ u = insert b r := by
    obtain ⟨hz, incl⟩ := Finset.mem_filter.mp hu
    obtain ⟨fu, cu, _⟩ := (mem u).mp hz
    obtain ⟨w, hw, rfl⟩ := extend_by_one incl (card.trans cu.symm)
    exact ((all w).mp ⟨hw,fu⟩).imp (congrArg (fun x => insert x r)) (congrArg (fun x => insert x r))
  have both : P (insert a r) ∧ P (insert b r) := by
    rcases pair s hs with rfl | rfl
    · exact ⟨hp,closed r fr card a b ne all hp⟩
    · exact ⟨closed r fr card b a ne.symm swap hp,hp⟩
  have inside (x : V) (hx : x ∉ r ∧ Δ.face (insert x r)) (px : P (insert x r)) :
      insert x r ∈ t :=
    Finset.mem_filter.mpr ⟨(mem _).mpr ⟨hx.2, (Finset.card_insert_of_notMem hx.1).trans card,
      px⟩, Finset.subset_insert _ _⟩
  have eq : t = {insert a r, insert b r} := by
    apply Finset.Subset.antisymm
    · intro u hu
      simpa only [Finset.mem_insert, Finset.mem_singleton] using pair u hu
    · exact Finset.insert_subset_iff.mpr ⟨inside a ha both.1,
        Finset.singleton_subset_iff.mpr (inside b hb both.2)⟩
  have diff : insert a r ≠ insert b r := by
    intro he
    have mem : a ∈ insert b r := he ▸ Finset.mem_insert_self _ _
    exact ha.1 ((Finset.mem_insert.mp mem).resolve_left ne)
  rw [eq, Finset.card_pair diff]

theorem HomologySphere.propagate (h : HomologySphere d Δ) {P : Finset V → Prop}
    (closed : Δ.ClosedAcross d P) {s : Finset V} (face : Δ.face s) (card : s.card = d)
    (start : P s) : ∀ t, Δ.face t → t.card = d → P t := by
  obtain ⟨z, hz, mem⟩ := property_cycle h closed
  obtain ⟨u, hu, all⟩ := property_cycle h (P := fun _ => True) (by unfold ClosedAcross; intros; trivial)
  have eq := h.homology.top.unique
    ⟨⟨s,(mem s).mpr ⟨face,card,start⟩⟩, hz⟩ ⟨⟨s,(all s).mpr ⟨face,card,trivial⟩⟩, hu⟩
  intro t ft ct
  have ht := (all t).mpr ⟨ft,ct,trivial⟩
  rw [← eq] at ht
  exact ((mem t).mp ht).2.2

#print axioms HomologySphere.propagate

end KiwiLean.P26a.FaceRing.Complex
