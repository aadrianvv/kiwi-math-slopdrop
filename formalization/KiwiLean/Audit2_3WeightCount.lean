module

public import KiwiLean.Audit2_3Budget

import Mathlib.Tactic.Ring

/-! Weight sums on degree-five monomials, grouped by their variable support. -/

@[expose] public section

namespace KiwiLean.Audit2_3

open Finset

/-- Total weights grouped by supports of sizes one through five. -/
def quinticWeightPolynomial (n : ℕ) : ℕ :=
  91*n + 234*n.choose 2 + 240*n.choose 3 + 120*n.choose 4 + 24*n.choose 5

private theorem shape_map_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {r : ℕ} (f : α → β) (hf : Function.Injective f) (m : Sym α r) :
    shape (Sym.map f m) = shape m := by
  change ((m.val.map f).toFinset.val.map (fun b => (m.val.map f).count b)) = _
  have hmap : Finset.map (⟨f, hf⟩ : α ↪ β) m.val.toFinset = Finset.image f m.val.toFinset :=
    Finset.map_eq_image _ _
  rw [Multiset.toFinset_map, ← hmap, Finset.map_val, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro a ha
  exact Multiset.count_map_eq_count f m.val hf.injOn a (Multiset.mem_toFinset.mp ha)

private abbrev FullSupport (α : Type*) [Fintype α] [DecidableEq α] :=
  {m : Sym α 5 // m.val.toFinset = univ}

private theorem full_support_iff {α : Type*} [Fintype α] [DecidableEq α] (m : Sym α 5) :
    m.val.toFinset = univ ↔ ∀ x : α, x ∈ m := by
  rw [eq_univ_iff_forall]
  simp only [Multiset.mem_toFinset]
  rfl

private noncomputable def fullToFixed {α : Type*} [DecidableEq α] (S : Finset α) :
    FullSupport S ≃ {m : Sym α 5 // m.val.toFinset = S} := by
  let toFixed (m : FullSupport S) : {m : Sym α 5 // m.val.toFinset = S} :=
    ⟨Sym.map Subtype.val m.val, by
      change (m.val.val.map Subtype.val).toFinset = S
      rw [Multiset.toFinset_map, m.property]
      ext x
      simp⟩
  apply Equiv.ofBijective toFixed
  constructor
  · intro m u h
    exact Subtype.ext (Sym.map_injective Subtype.val_injective 5 (congrArg Subtype.val h))
  · intro m
    let label (x : {x // x ∈ m.val}) : S :=
      ⟨x.val, Eq.mp (congrArg (fun T : Finset α => x.val ∈ T) m.property)
        (Multiset.mem_toFinset.mpr x.property)⟩
    let mor := Sym.map label m.val.attach
    have hall : mor.val.toFinset = univ := (full_support_iff mor).mpr (fun x => by
      have hx : x.val ∈ m.val := Multiset.mem_toFinset.mp
        (Eq.mpr (congrArg (fun T : Finset α => x.val ∈ T) m.property) x.property)
      exact Sym.mem_map.mpr ⟨⟨x.val, hx⟩, Sym.mem_attach _ _, Subtype.ext rfl⟩)
    refine ⟨⟨mor, hall⟩, Subtype.ext ?_⟩
    change Sym.map Subtype.val (Sym.map label m.val.attach) = m.val
    rw [Sym.map_map]
    exact Sym.attach_map_coe _

private theorem fullToFixed_shape {α : Type*} [DecidableEq α] (S : Finset α)
    (m : FullSupport S) : shape (fullToFixed S m).val = shape m.val := by
  change shape (Sym.map Subtype.val m.val) = shape m.val
  exact shape_map_injective _ Subtype.val_injective m.val

private noncomputable def fullSupportCongr {α β : Type*}
    [DecidableEq α] [DecidableEq β] [Fintype α] [Fintype β] (e : α ≃ β) :
    FullSupport α ≃ FullSupport β := by
  refine Equiv.subtypeEquiv (Sym.equivCongr e) fun m => ?_
  rw [full_support_iff, full_support_iff]
  constructor
  · intro h b
    exact Sym.mem_map.mpr ⟨e.symm b, h _, e.apply_symm_apply b⟩
  · intro h a
    obtain ⟨y, hy, he⟩ := Sym.mem_map.mp (h (e a))
    rwa [e.injective he] at hy

/-- The total weight on monomials with a specified full support of size `k`. -/
def fullSupportWeight (w : Multiset ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ m ∈ (univ : Finset (Sym (Fin k) 5)).filter (fun m => m.val.toFinset = univ), w (shape m)

private theorem fixedSupport_sum {α : Type*} [DecidableEq α] [Fintype α]
    (w : Multiset ℕ → ℕ) (S : Finset α) :
    (∑ m ∈ (univ : Finset (Sym α 5)).filter (fun m => m.val.toFinset = S), w (shape m)) =
      fullSupportWeight w S.card := by
  let fT : Fintype {m : Sym α 5 // m.val.toFinset = S} := Fintype.ofFinite _
  let fU : Fintype (FullSupport (Fin S.card)) := Fintype.ofFinite _
  let fS : Fintype (FullSupport S) := Fintype.ofFinite _
  let T := (univ : Finset (Sym α 5)).filter (fun q => q.val.toFinset = S)
  let U := (univ : Finset (Sym (Fin S.card) 5)).filter (fun q => q.val.toFinset = univ)
  have hT (m : Sym α 5) : m ∈ T ↔ m.val.toFinset = S := mem_filter_univ m
  have hU (m : Sym (Fin S.card) 5) : m ∈ U ↔ m.val.toFinset = univ := mem_filter_univ m
  change (∑ m ∈ T, w (shape m)) = ∑ m ∈ U, w (shape m)
  rw [sum_subtype (F := fT) T hT, sum_subtype (F := fU) U hU]
  let e : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (by simp))
  refine (Fintype.sum_equiv (fullToFixed S).symm _
    (fun m : FullSupport S => w (shape m.val)) fun m => ?_).trans ?_
  · have he := fullToFixed_shape S ((fullToFixed S).symm m)
    simp only [Equiv.apply_symm_apply] at he
    exact congrArg w he
  · refine Fintype.sum_equiv (fullSupportCongr e) _ _ (fun m => ?_)
    exact congrArg w (shape_map_injective _ e.injective _).symm

/-- Group the total weight of the quintics according to the size of their supports. -/
theorem quintic_weight_by_support {α : Type*} [DecidableEq α] [Fintype α]
    (w : Multiset ℕ → ℕ) :
    (∑ m : Sym α 5, w (shape m)) =
      ∑ k ∈ range 6, (Fintype.card α).choose k * fullSupportWeight w k := by
  let g (m : Sym α 5) := m.val.toFinset
  have hg (m : Sym α 5) (hm : m ∈ (univ : Finset (Sym α 5))) : (g m).card ∈ range 6 :=
    mem_range.mpr ((Multiset.toFinset_card_le _).trans_eq m.property |>.trans_lt (by decide))
  rw [← sum_fiberwise_of_maps_to (g := fun m => (g m).card) hg]
  apply sum_congr rfl
  intro k _
  have hm (m : Sym α 5) (h : m ∈ univ.filter (fun m => (g m).card = k)) :
      g m ∈ (univ : Finset α).powersetCard k :=
    mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp h).2⟩
  rw [← sum_fiberwise_of_maps_to (g := g) hm]
  have hel (S : Finset α) (hS : S ∈ (univ : Finset α).powersetCard k) :
      (∑ i ∈ (univ.filter (fun m => (g m).card = k)).filter (fun m => g m = S), w (shape i)) =
        fullSupportWeight w k := by
    have hc := (mem_powersetCard.mp hS).2
    have he : (univ.filter (fun m => (g m).card = k)).filter (fun m => g m = S) =
        univ.filter (fun m => g m = S) := by
      ext m
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro h
      exact h.symm ▸ hc
    rw [he, ← hc]
    exact fixedSupport_sum w S
  rw [sum_const_nat hel, card_powersetCard, Fintype.card]

private def augmentFull {k : ℕ} (hk : k ≤ 5) (m : Sym (Fin k) (5-k)) : Sym (Fin k) 5 :=
  ⟨(univ : Finset (Fin k)).val + m.val, by
    simp only [Multiset.card_add, ← card_def, card_fin, m.property]
    omega⟩

private theorem fullSupportWeight_small (w : Multiset ℕ → ℕ) (k : ℕ) (hk : k ≤ 5) :
    fullSupportWeight w k = ∑ m : Sym (Fin k) (5-k), w (shape (augmentFull hk m)) := by
  have hs : (univ : Finset (Sym (Fin k) 5)).filter (fun m => m.val.toFinset = univ) =
      (univ : Finset (Sym (Fin k) (5-k))).image (augmentFull hk) := by
    ext m
    rw [mem_filter_univ, mem_image]
    constructor
    · intro h
      have hd : (univ : Finset (Fin k)).val ≤ m.val := by
        have ht := Multiset.dedup_le m.val
        rw [← Multiset.toFinset_val, h] at ht
        exact ht
      let rest : Sym (Fin k) (5-k) := ⟨m.val - (univ : Finset (Fin k)).val, by
        rw [Multiset.card_sub hd, m.property, ← card_def, card_fin]⟩
      exact ⟨rest, mem_univ _, Subtype.ext (add_tsub_cancel_of_le hd)⟩
    · rintro ⟨u, -, rfl⟩
      apply (full_support_iff _).mpr
      intro a
      change a ∈ (univ : Finset (Fin k)).val + u.val
      exact Multiset.mem_add.mpr (Or.inl (mem_univ a))
  rw [fullSupportWeight, hs, sum_image]
  intro x _ y _ he
  exact Subtype.ext (add_left_cancel (congrArg Subtype.val he))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem local_quintic_weights :
    fullSupportWeight quinticWeight 0 = 0 ∧ fullSupportWeight quinticWeight 1 = 91 ∧
    fullSupportWeight quinticWeight 2 = 234 ∧ fullSupportWeight quinticWeight 3 = 240 ∧
    fullSupportWeight quinticWeight 4 = 120 ∧ fullSupportWeight quinticWeight 5 = 24 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [fullSupportWeight_small quinticWeight _ (by decide)] <;> decide

/-- Exact total of the dual weights over quintic monomials in any finite alphabet. -/
theorem totalQuinticWeight_eq_polynomial (α : Type*) [DecidableEq α] [Fintype α] :
    totalQuinticWeight α = quinticWeightPolynomial (Fintype.card α) := by
  rw [totalQuinticWeight, quintic_weight_by_support]
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := local_quintic_weights
  simp only [quinticWeightPolynomial, sum_range_succ, sum_range_zero, h0, h1, h2, h3, h4, h5,
    Nat.choose_one_right]
  ring

#print axioms quintic_weight_by_support
#print axioms totalQuinticWeight_eq_polynomial

end KiwiLean.Audit2_3
