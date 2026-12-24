import KiwiLean.R418.ContactGrid

/-!
# Nesting of contact fibres

Let B be indiscernible over the parameters defining an outer fibre
and contained in that fibre. A contact y to B outside the outer
fibre could distinguish a column without marking the outer address.
Copying that contact along B gives precisely the forbidden grids.
-/

set_option autoImplicit false

namespace KiwiLean.R418.CanonicalLayers

open Finset StronglyMinimalAction

variable {α : Type*} [Countable α] [Infinite α] [DecidableEq α]
    {G : Subgroup (Equiv.Perm α)} {A B : Set α} {a b : α}

private theorem Tame.copy_rows (H : Tame G) (left : Row G A) (ha : a ∈ A)
    {m : ℕ} (y : Fin m → α) (off : ∀ i, y i ∉ fibre G A a) :
    ∃ (P : Finset α) (h : Fin m → G), P.card = 4 ∧ (P : Set α) ⊆ A ∧
      (∀ i, Fixes G P (h i)) ∧ (∀ i j, (h i).val (y j) = y j) ∧
      (∀ i, (h i).val a ∈ A) ∧ Function.Injective fun i => (h i).val a := by
  classical
  have one (i) : ∃ c, ∀ b, b ≠ c → y i ∉ fibre G A b := by
    by_cases ok : SetIndiscernible G A {y i}
    · exact ⟨a,fun _ _ h => h.2.1 ok⟩
    obtain ⟨c,hc⟩ := H.break left ok
    exact ⟨c,fun b ne h => ne (H.unique left h hc)⟩
  choose c avoid using one
  obtain ⟨P,sub,card⟩ := (left.large.sdiff (Set.finite_singleton a)).exists_subset_card_eq 4
  let W := A \ ((P : Set α) ∪ Set.range c)
  let _ : Infinite W := (left.large.sdiff (P.finite_toSet.union (Set.finite_range c))).to_subtype
  let j : Fin m ↪ W := Fin.valEmbedding.trans (Infinite.natEmbedding W)
  let D := P ∪ univ.image y
  have free (i) (t) (ht : t ∈ D) : t ∉ fibre G A a ∧ t ∉ fibre G A (j i).val := by
    rcases mem_union.mp ht with hp | hy
    · obtain ⟨mem,ne⟩ := sub hp
      exact ⟨H.internal left mem ne,H.internal left mem
        (fun e => (j i).property.2 (Or.inl (e ▸ hp)))⟩
    · obtain ⟨k,_,rfl⟩ := mem_image.mp hy
      exact ⟨off _,avoid _ _ (fun e => (j i).property.2 (Or.inr ⟨_,e.symm⟩))⟩
  choose h fix hit _ using fun i => H.free left ha (j i).property.1 D (free i)
  refine ⟨P,h,card,fun _ hx => (sub hx).1,?_,?_,?_,?_⟩
  · exact fun i t ht => fix i t (mem_union_left _ ht)
  · exact fun i k => fix i _ (mem_union_right _ (mem_image_of_mem y (mem_univ k)))
  · intro i
    rw [hit]
    exact (j i).property.1
  · intro i k eq
    exact j.injective (Subtype.ext ((hit i).symm.trans (eq.trans (hit k))))

theorem Tame.nested (H : Tame G) (left : Row G A) (right : Row G B)
    (ha : a ∈ A) (sub : B ⊆ fibre G A a)
    (S : Finset α) (card : S.card = 4) (sa : (S : Set α) ⊆ A)
    (ind : SetIndiscernible G B (insert a S)) : fibre G B b ⊆ fibre G A a := by
  classical
  intro z hz
  by_contra outside
  apply H.no_grids
  intro m
  obtain ⟨Q,sq,cq⟩ := (right.large.sdiff (Set.finite_singleton b)).exists_subset_card_eq 4
  have qb : (Q : Set α) ⊆ B := fun _ h => (sq h).1
  let W := B \ (Q : Set α)
  let _ : Infinite W := (right.large.sdiff Q.finite_toSet).to_subtype
  let j : Fin m ↪ W := Fin.valEmbedding.trans (Infinite.natEmbedding W)
  let e : Fin m ↪ B := j.trans ⟨Set.inclusion Set.sdiff_subset,Set.inclusion_injective _⟩
  have ind' := set_indisc_outside_internal_names G B (insert a S) Q ind (fun _ h => qb h)
  have bin : b ∈ W := ⟨hz.1,fun h => (sq h).2 rfl⟩
  choose g fg hit _ using fun i => ind'.swap bin (j i).property
  let y (i) := (g i).val z
  have col (i) : y i ∈ fibre G B (e i).val := by
    have fix : Fixes G Q (g i) := fun t ht => fg i _ (mem_union_right _ ht)
    have mem := (H.move right Q cq qb hz.1 (g i) fix
      (by rw [hit]; exact (j i).property.1) _).mpr hz
    rw [hit] at mem
    exact mem
  have out (i) : y i ∉ fibre G A a := by
    have fix : Fixes G S (g i) := fun t ht => fg i _ (mem_union_left _ (mem_insert_of_mem ht))
    have ga : (g i).val a = a := fg i _ (mem_union_left _ (mem_insert_self _ _))
    have eq := H.move left S card sa ha (g i) fix (by rw [ga]; exact ha) z
    rw [ga] at eq
    exact eq.not.mpr outside
  obtain ⟨P,h,cp,pa,fix,keep,inside,inj⟩ := H.copy_rows left ha y out
  exact H.grid left right ha sub P Q cp cq pa qb e y col h fix keep inside inj

#print axioms Tame.nested

end KiwiLean.R418.CanonicalLayers
