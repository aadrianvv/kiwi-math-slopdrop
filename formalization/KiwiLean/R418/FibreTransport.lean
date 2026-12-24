import KiwiLean.R418.FourPointFibre

/-!
# Transport of contact fibres

A group element need only carry the distinguished point and four
entries into the target row. No preservation of the infinite rows
themselves is needed.
-/

set_option autoImplicit false

namespace KiwiLean.R418.CanonicalLayers

open Finset StronglyMinimalAction

variable {α : Type*} {G : Subgroup (Equiv.Perm α)} {A B : Set α} {a : α}

theorem SetIndiscernible.translate {D : Finset α} (ind : SetIndiscernible G A D)
    (g : G) : SetIndiscernible G (g.val '' A) (D.map g.val.toEmbedding) := by
  intro n p q
  let e : A ≃ (g.val '' A) := (g.val.image A)
  obtain ⟨f,hf,ff,mv⟩ := ind n (p.trans e.symm.toEmbedding) (q.trans e.symm.toEmbedding)
  let u := g * (⟨f,hf⟩ : G) * g⁻¹
  have act (x : α) : u.val (g.val x) = g.val (f x) := by
    change g.val (f (g.val.symm (g.val x))) = _
    rw [g.val.symm_apply_apply]
  refine ⟨u.val,u.property,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact (act x).trans (congrArg g.val (ff _ hx))
  · intro i
    have eq (z : g.val '' A) : g.val (e.symm z).val = z.val :=
      congrArg Subtype.val (e.apply_symm_apply z)
    change u.val (p i).val = (q i).val
    rw [← eq (p i),act]
    exact (congrArg g.val (mv i)).trans (eq _)

theorem Row.translate (row : Row G A) (g : G) : Row G (g.val '' A) :=
  ⟨row.large.image g.val.injective.injOn,by simpa using row.ind.translate g⟩

private theorem fibre_translate {y : α} (h : y ∈ fibre G A a) (g : G) :
    g.val y ∈ fibre G (g.val '' A) (g.val a) := by
  refine ⟨Set.mem_image_of_mem _ h.1,fun ok => h.2.1 ?_,?_⟩
  · have e : (g⁻¹).val '' (g.val '' A) = A := by
      rw [Set.image_image]
      simp
    have inv (z : α) : (g⁻¹).val (g.val z) = z := g.val.symm_apply_apply _
    simpa only [e,map_singleton,Equiv.toEmbedding_apply,inv] using ok.translate g⁻¹
  · have e : g.val '' (A \ {a}) = (g.val '' A) \ {g.val a} := by
      rw [Set.image_sdiff g.val.injective,Set.image_singleton]
    simpa only [e,map_singleton,Equiv.toEmbedding_apply] using h.2.2.translate g

variable [Countable α] [Infinite α] [DecidableEq α]

theorem Tame.transfer (H : Tame G) (left : Row G A) (right : Row G B)
    (S : Finset α) (card : S.card = 4) (sub : (S : Set α) ⊆ A) (ha : a ∈ A)
    (g : G) (inside : ∀ t ∈ S, g.val t ∈ B) (ga : g.val a ∈ B) (y : α) :
    g.val y ∈ fibre G B (g.val a) ↔ y ∈ fibre G A a := by
  have shared : ((S.map g.val.toEmbedding : Finset α) : Set α) ⊆ (g.val '' A) ∩ B := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ht
    exact ⟨Set.mem_image_of_mem _ (sub hx),inside _ hx⟩
  rw [← H.four (left.translate g) right _ (by rw [card_map,card]) shared
    ⟨Set.mem_image_of_mem _ ha,ga⟩]
  refine ⟨fun h => ?_,fun h => fibre_translate h g⟩
  have e : (g⁻¹).val '' (g.val '' A) = A := by
    rw [Set.image_image]
    simp
  have inv (z : α) : (g⁻¹).val (g.val z) = z := g.val.symm_apply_apply _
  simpa only [e,inv] using fibre_translate h g⁻¹

theorem Tame.move (H : Tame G) (row : Row G A)
    (S : Finset α) (card : S.card = 4) (sub : (S : Set α) ⊆ A) (ha : a ∈ A)
    (g : G) (fix : Fixes G S g) (ga : g.val a ∈ A) (y : α) :
    g.val y ∈ fibre G A (g.val a) ↔ y ∈ fibre G A a :=
  H.transfer row row S card sub ha g (fun t ht => by rw [fix _ ht]; exact sub ht) ga y

#print axioms Tame.transfer

end KiwiLean.R418.CanonicalLayers
