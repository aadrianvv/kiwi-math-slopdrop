module

public import KiwiLean.P26a.LinkSubstitution

public section

/-!
# Mapping the ideals of stars to and from vertex links

A star at a nonempty face is a cone on the corresponding star in a
vertex link. Its nonface ideal is compatible with apex elimination.
-/

set_option autoImplicit false

namespace KiwiLean.P26a.FaceRing.Stars

open MvPolynomial

variable {V F : Type*} [DecidableEq V] [Field F] {Δ : Complex V} {v : V}

@[expose] def join (Δ : Complex V) (v : V) (s : Finset (Δ.Neighbors v)) : Finset V :=
  insert v (s.image Subtype.val)

theorem to_join {s : Finset V} (hs : Δ.face s) (hv : v ∈ s) :
    ∃ t, (Δ.link v).face t ∧ join Δ v t = s := by
  classical
  let t := s.subtype (Δ.Edge v)
  have he : join Δ v t = s := by
    ext z
    constructor
    · intro hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hv
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_subtype.mp hi
    · intro hz
      by_cases eq : v = z
      · exact eq ▸ Finset.mem_insert_self _ _
      · have edge : Δ.Edge v z := ⟨eq, Δ.down
          (Finset.insert_subset_iff.mpr ⟨hv,Finset.singleton_subset_iff.mpr hz⟩) hs⟩
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨⟨z,edge⟩, Finset.mem_subtype.mpr hz, rfl⟩)
  refine ⟨t,?_,he⟩
  change Δ.face (join Δ v t)
  rwa [he]

variable (Δ v) (s : Finset (Δ.Neighbors v))

theorem lift_mon (t : Finset (Δ.Neighbors v)) :
    liftLink Δ v (mon F t) = mon F (t.image Subtype.val) := by
  rw [mon, mon, map_prod, Finset.prod_image (Subtype.val_injective.injOn)]
  simp only [liftLink,rename_X]

theorem lift_ideal {q : MvPolynomial (Δ.Neighbors v) F}
    (h : q ∈ ideal (Δ.link v) F s) : liftLink Δ v q ∈ ideal Δ F (join Δ v s) := by
  suffices incl : ideal (Δ.link v) F s ≤
      Ideal.comap (liftLink Δ v) (ideal Δ F (join Δ v s)) from incl h
  apply ideal_le
  intro t bad
  change liftLink Δ v (mon F t) ∈ ideal Δ F (join Δ v s)
  rw [lift_mon]
  apply mon_mem
  intro good
  apply bad
  change Δ.face (insert v ((s ∪ t).image Subtype.val))
  rw [Finset.image_union, ← Finset.insert_union]
  exact good

variable [Fintype (Δ.Neighbors v)] (x : V → F)

theorem substitute_ideal {p : MvPolynomial V F}
    (h : p ∈ ideal Δ F (join Δ v s)) : substitute Δ v x p ∈ ideal (Δ.link v) F s := by
  classical
  suffices incl : ideal Δ F (join Δ v s) ≤
      Ideal.comap (substitute Δ v x) (ideal (Δ.link v) F s) from incl h
  apply ideal_le
  intro t bad
  change substitute Δ v x (mon F t) ∈ ideal (Δ.link v) F s
  by_cases good : ∀ i ∈ t, i ≠ v → Δ.Edge v i
  · let u := t.subtype (Δ.Edge v)
    have image : u.image Subtype.val = t.erase v := by
      ext z
      constructor
      · intro hz
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
        exact Finset.mem_erase.mpr ⟨i.property.1.symm, Finset.mem_subtype.mp hi⟩
      · intro hz
        obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hz
        exact Finset.mem_image.mpr ⟨⟨z,good z mem ne⟩,Finset.mem_subtype.mpr mem,rfl⟩
    have nonface : ¬ (Δ.link v).face (s ∪ u) := by
      intro face
      change Δ.face (insert v ((s ∪ u).image Subtype.val)) at face
      rw [Finset.image_union,image,← Finset.insert_union] at face
      apply bad
      apply Δ.down _ face
      intro z hz
      rcases Finset.mem_union.mp hz with hs | ht
      · exact Finset.mem_union_left _ hs
      · by_cases eq : z = v
        · exact Finset.mem_union_left _ (Finset.mem_insert.mpr (Or.inl eq))
        · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨eq,ht⟩)
    have kill : substitute Δ v x (mon F (t.erase v)) ∈ ideal (Δ.link v) F s := by
      rw [← image, ← lift_mon, substitute_lift]
      exact mon_mem nonface
    apply Ideal.mem_of_dvd _ _ kill
    apply map_dvd
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.erase_subset _ _)
  · push Not at good
    obtain ⟨i,hi,ne,bad⟩ := good
    rw [mon, map_prod, Finset.prod_eq_zero hi (substitute_other Δ v x ne bad)]
    exact Ideal.zero_mem _

#print axioms lift_ideal
#print axioms substitute_ideal

end KiwiLean.P26a.FaceRing.Stars
