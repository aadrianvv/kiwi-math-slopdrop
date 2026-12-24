import KiwiLean.R418.CanonicalReducedCore

/-!
# Moving all but one point out of a finite set

In a reduced action algebraic dependence between points is a partial
order. Take a minimal point of a finite set. Every other point has
infinite orbit under its stabilizer, so the whole remainder can be
moved off any prescribed finite set at once.
-/

set_option autoImplicit false

namespace KiwiLean.R418.CanonicalLayers

open Finset IntrinsicAlgebraicity

variable {α : Type*} {G : Subgroup (Equiv.Perm α)}

theorem escape (x : α) (S : Finset α)
    (inf : ∀ a ∈ S, (fixedOrbit G x a).Infinite) (D : Finset α) :
    ∃ g : G, g.val x = x ∧ ∀ a ∈ S, g.val a ∉ D := by
  classical
  induction S using Finset.induction_on generalizing D with
  | empty => exact ⟨1,rfl,by simp⟩
  | @insert a S ha ih =>
    have move (d : D) : ∃ k : G, k.val x = x ∧ (d.val ∈ fixedOrbit G x a → k.val d.val ∉ D) := by
      by_cases mem : d.val ∈ fixedOrbit G x a
      · obtain ⟨g,gx,gd⟩ := mem
        obtain ⟨b,⟨h,hx,hb⟩,off⟩ :=
          (inf a (mem_insert_self _ _)).exists_notMem_finset D
        refine ⟨h*g⁻¹,?_,fun _ => ?_⟩
        · change h.val (g.val.symm x) = x
          rw [g.val.symm_apply_eq.mpr gx.symm,hx]
        · change h.val (g.val.symm d.val) ∉ D
          rwa [← gd,g.val.symm_apply_apply,hb]
      · exact ⟨1,rfl,fun h => (mem h).elim⟩
    choose k kx off using move
    let bad := D ∪ univ.biUnion fun d : D => D.map (k d).val.symm.toEmbedding
    obtain ⟨g,gx,free⟩ := ih (fun s hs => inf s (mem_insert_of_mem hs)) bad
    by_cases hit : g.val a ∈ D
    · let d : D := ⟨g.val a,hit⟩
      refine ⟨k d * g,show (k d).val (g.val x) = x by rw [gx,kx],?_⟩
      intro b hb
      rcases mem_insert.mp hb with rfl | inS
      · exact off d ⟨g,gx,rfl⟩
      · intro covered
        apply free b inS
        apply mem_union_right
        exact mem_biUnion.mpr ⟨d,mem_univ _,mem_map.mpr
          ⟨_,covered,(k d).val.symm_apply_apply _⟩⟩
    · refine ⟨g,gx,?_⟩
      intro b hb
      rcases mem_insert.mp hb with rfl | inS
      · exact hit
      · exact fun h => free b inS (mem_union_left _ h)

theorem isolate (red : Reduced G) {S : Finset α} (nonempty : S.Nonempty) :
    ∃ x ∈ S, ∀ D : Finset α, ∃ g : G, g.val x = x ∧ ∀ a ∈ S, a ≠ x → g.val a ∉ D := by
  classical
  let lower (a : α) := S.filter fun b => Algebraic G a b
  obtain ⟨x,hx,minimal⟩ := exists_min_image S (fun a => (lower a).card) nonempty
  have inf : ∀ y ∈ S.erase x, (fixedOrbit G x y).Infinite := by
    intro y hy fin
    obtain ⟨ne,inS⟩ := mem_erase.mp hy
    have dep := (finite_stabilizer_orbit_iff G x y).mp fin
    apply (Nat.not_lt_of_ge (minimal y inS))
    apply card_lt_card
    constructor
    · intro a ha
      obtain ⟨ina,ya⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨ina,algebraic_trans G dep ya⟩
    · intro le
      have m : x ∈ lower x := mem_filter.mpr ⟨hx,algebraic_refl G x⟩
      exact ne (red.2 y x (mem_filter.mp (le m)).2 dep)
  refine ⟨x,hx,fun D => ?_⟩
  obtain ⟨g,gx,off⟩ := escape x _ inf D
  exact ⟨g,gx,fun a ha ne => off _ (mem_erase.mpr ⟨ne,ha⟩)⟩

#print axioms isolate

end KiwiLean.R418.CanonicalLayers
