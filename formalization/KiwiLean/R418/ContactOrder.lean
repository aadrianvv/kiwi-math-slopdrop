import KiwiLean.R418.FibreTransport

/-!
# No infinite strict descent of contact fibres

A distinguished point and four auxiliary entries suffice to name
each fibre uniformly. Strict inclusion of the sets they name is
therefore an invariant relation on pairs of five-tuples. An infinite
strictly descending sequence would give the order property.
-/

set_option autoImplicit false

namespace KiwiLean.R418.CanonicalLayers

open Finset

variable {α : Type*} [Countable α] [Infinite α] [DecidableEq α]
    {G : Subgroup (Equiv.Perm α)} {A : Set α} {a : α}

def namedFibre (G : Subgroup (Equiv.Perm α)) (v : Fin 5 → α) : Set α :=
  {y | ∃ A, Row G A ∧ Function.Injective (fun i : Fin 4 => v i.succ) ∧
    (∀ i : Fin 4, v i.succ ∈ A) ∧ y ∈ fibre G A (v 0)}

theorem Tame.name (H : Tame G) (row : Row G A) (ha : a ∈ A) :
    ∃ v, namedFibre G v = fibre G A a := by
  let _ := row.large.to_subtype
  let p : Fin 4 ↪ A := Fin.valEmbedding.trans (Infinite.natEmbedding A)
  let v : Fin 5 → α := Fin.cons a (fun i => (p i).val)
  have inj : Function.Injective (fun i : Fin 4 => v i.succ) :=
    Subtype.val_injective.comp p.injective
  have inside (i : Fin 4) : v i.succ ∈ A := (p i).property
  refine ⟨v,Set.Subset.antisymm ?_ (fun _ h => ⟨A,row,inj,inside,h⟩)⟩
  rintro y ⟨B,right,_,bin,hy⟩
  let S := univ.image fun i : Fin 4 => v i.succ
  have card : S.card = 4 := by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have sub : (S : Set α) ⊆ A ∩ B := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨inside i,bin i⟩
  rw [H.four row right _ card sub ⟨ha,hy.1⟩]
  exact hy

private theorem named_forward (H : Tame G) (g : G) {v : Fin 5 → α} {y : α}
    (h : y ∈ namedFibre G v) : g.val y ∈ namedFibre G (g.val ∘ v) := by
  obtain ⟨A,row,inj,inside,h⟩ := h
  let S := univ.image fun i : Fin 4 => v i.succ
  have card : S.card = 4 := by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  have sub : (S : Set α) ⊆ A := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact inside i
  exact ⟨_,row.translate g,g.val.injective.comp inj,fun i => Set.mem_image_of_mem _ (inside i),
    (H.transfer row (row.translate g) S card sub h.1 g
      (fun _ h => Set.mem_image_of_mem _ (sub h)) (Set.mem_image_of_mem _ h.1) _).mpr h⟩

private theorem named_le (H : Tame G) (g : G) (v w : Fin 5 → α) :
    namedFibre G (g.val ∘ v) ⊆ namedFibre G (g.val ∘ w) ↔
      namedFibre G v ⊆ namedFibre G w := by
  have eq (z : Fin 5 → α) : (g⁻¹).val ∘ (g.val ∘ z) = z :=
    funext fun _ => g.val.symm_apply_apply _
  have inv (y : α) : (g⁻¹).val (g.val y) = y := g.val.symm_apply_apply _
  constructor
  · intro le y hy
    have mem := named_forward H g⁻¹ (le (named_forward H g hy))
    rwa [eq,inv] at mem
  · intro le y hy
    obtain ⟨t,rfl⟩ := g.val.surjective y
    have mem := named_forward H g⁻¹ hy
    rw [eq,inv] at mem
    exact named_forward H g (le mem)

theorem Tame.no_chain (H : Tame G) (C : ℕ → Set α)
    (names : ∀ i, ∃ v, namedFibre G v = C i) (decr : ∀ i, C (i+1) ⊂ C i) : False := by
  let R (v w : Fin 5 → α) := namedFibre G v ⊂ namedFibre G w
  have inv (g : G) (v w : Fin 5 → α) : R (g.val ∘ v) (g.val ∘ w) ↔ R v w :=
    and_congr (named_le H g v w) (named_le H g w v).not
  apply finite_rate_no_invariant_tuple_order G H.oligo H.low
    (no_unary_halfgraphs_of_stability G H.stable) R inv
  choose v hv using names
  have anti : StrictAnti C := strictAnti_nat_of_succ_lt decr
  intro n
  refine ⟨fun i => v i.val,fun i => ⟨v i.val,fun j => ?_⟩⟩
  rw [show R (v i.val) (v j.val) = (namedFibre G (v i.val) ⊂ namedFibre G (v j.val))
    from rfl,hv,hv]
  exact anti.lt_iff_gt

#print axioms Tame.no_chain

end KiwiLean.R418.CanonicalLayers
