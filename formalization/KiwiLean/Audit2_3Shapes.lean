module

public import KiwiLean.Audit2_3Basic
public import Mathlib.Data.Fintype.EquivFin

/-!
# Local relabelling and finite patterns for sextic incidences

A sextic uses at most six symbols. Its quintic shadow is obtained by
erasing one occurrence of a symbol in its support. An injection on that
support preserves the shadow and all multiplicity shapes. The encoding may
also retain one or two distinguished symbols outside the support.
-/

@[expose] public section

namespace KiwiLean.Audit2_3

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {r : ℕ}

theorem exists_encoding (S : Finset α) {k : ℕ} (hS : S.card ≤ k) (hk : 0 < k) :
    ∃ f : α → Fin k, Set.InjOn f (S : Set α) := by
  classical
  let e := Fintype.equivFin S
  have h := (Fintype.card_coe S) ▸ hS
  let encode (x : α) : Fin k :=
    if hx : x ∈ S then Fin.castLE h (e ⟨x, hx⟩) else ⟨0, hk⟩
  refine ⟨encode, fun x hx y hy he => ?_⟩
  change x ∈ S at hx
  change y ∈ S at hy
  simp only [encode, dite_eq_left hx, dite_eq_left hy] at he
  have he' : e ⟨x, hx⟩ = e ⟨y, hy⟩ :=
    Fin.ext (congrArg (fun i : Fin k => i.val) he)
  exact congrArg Subtype.val (e.injective he')

theorem support_card_le (M : Sym α r) : M.val.toFinset.card ≤ r :=
  M.val.toFinset_card_le.trans_eq M.property

theorem exists_encoding_shape (M : Sym α 6) :
    ∃ f : α → Fin 6, Set.InjOn f (M.val.toFinset : Set α) :=
  exists_encoding M.val.toFinset (support_card_le M) (by decide)

theorem exists_encoding_mark (M : Sym α 6) (i : α) :
    ∃ f : α → Fin 7, Set.InjOn f ((insert i M.val.toFinset : Finset α) : Set α) :=
  exists_encoding _ ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (support_card_le M)))
    (by decide)

theorem exists_encoding_pair (M : Sym α 6) (i j : α) :
    ∃ f : α → Fin 8, Set.InjOn f ((insert i (insert j M.val.toFinset) : Finset α) : Set α) :=
  exists_encoding _ ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (support_card_le M))))) (by decide)

theorem count_map_of_injOn {S : Finset α} {f : α → β}
    (hf : Set.InjOn f (S : Set α)) (M : Sym α r)
    (hS : M.val.toFinset ⊆ S) {i : α} (hi : i ∈ S) :
    (M.map f).val.count (f i) = M.val.count i := by
  change (M.val.map f).count (f i) = M.val.count i
  by_cases him : i ∈ M.val
  · exact Multiset.count_map_eq_count f _ (fun x hx y hy he =>
      hf (hS (Multiset.mem_toFinset.mpr hx)) (hS (Multiset.mem_toFinset.mpr hy)) he) i him
  · rw [Multiset.count_eq_zero_of_notMem him, Multiset.count_eq_zero]
    rintro h
    obtain ⟨j, hj, he⟩ := Multiset.mem_map.mp h
    exact him (hf (hS (Multiset.mem_toFinset.mpr hj)) hi he ▸ hj)

theorem shape_map_of_injOn (M : Sym α r) {f : α → β}
    (hf : Set.InjOn f (M.val.toFinset : Set α)) : shape (M.map f) = shape M := by
  unfold shape
  change (M.val.map f).toFinset.val.map _ = _
  rw [Multiset.toFinset_map, Finset.image_val_of_injOn hf, Multiset.map_map]
  apply Multiset.map_congr rfl
  intro i hi
  exact count_map_of_injOn hf M Subset.rfl hi

/-- Erase one occurrence of a variable belonging to a monomial's support. -/
def eraseVariable (M : Sym α (r + 1)) (i : M.val.toFinset) : Sym α r :=
  ⟨M.val.erase i.val, by
    rw [Multiset.card_erase_of_mem (Multiset.mem_toFinset.mp i.property), M.property, Nat.pred_succ]⟩

private theorem exists_eraseVariable {q : Sym α r} {M : Sym α (r + 1)}
    (hq : q.val ≤ M.val) : ∃ i : M.val.toFinset, eraseVariable M i = q := by
  have hcard : (M.val - q.val).card = 1 := by
    rw [Multiset.card_sub hq, M.property, q.property, Nat.add_sub_cancel_left]
  obtain ⟨i, hi⟩ := Multiset.card_eq_one.mp hcard
  have hmi : i ::ₘ q.val = M.val := by
    have hd := Multiset.sub_add_cancel hq
    rw [hi, Multiset.singleton_add] at hd
    exact hd
  have him : i ∈ M.val := hmi ▸ Multiset.mem_cons_self i q.val
  refine ⟨⟨i, Multiset.mem_toFinset.mpr him⟩, Subtype.ext ?_⟩
  change M.val.erase i = q.val
  rw [← hmi, Multiset.erase_cons_head]

section Shadows

variable [Fintype α] [Fintype β]

theorem mem_shadow_iff {M : Sym α 6} {q : Sym α 5} :
    q ∈ shadow M ↔ q.val ≤ M.val := by
  change q ∈ univ.filter (fun p : Sym α 5 => p.val ≤ M.val) ↔ _
  exact ⟨fun h => (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩

/-- Compute the shadow using only the at most six variables of the monomial. -/
theorem shadow_eq_eraseImage (M : Sym α 6) :
    shadow M = M.val.toFinset.attach.image (eraseVariable M) := by
  ext q
  rw [mem_shadow_iff, Finset.mem_image]
  exact ⟨fun h => by
    obtain ⟨i, he⟩ := exists_eraseVariable h
    exact ⟨i, Finset.mem_attach _ _, he⟩,
    fun ⟨i, _, hi⟩ => hi ▸ Multiset.erase_le i.val M.val⟩

/-- Relabelling preserves the shadow as an image, even if symbols collide. -/
theorem shadow_map_image (M : Sym α 6) (f : α → β) :
    shadow (M.map f) = (shadow M).image (Sym.map f) := by
  ext q
  constructor
  · intro hq
    obtain ⟨j, hj⟩ := exists_eraseVariable (mem_shadow_iff.mp hq)
    have hjmem : j.val ∈ M.val.map f := Multiset.mem_toFinset.mp j.property
    obtain ⟨i, hi, hij⟩ := Multiset.mem_map.mp hjmem
    let ip : M.val.toFinset := ⟨i, Multiset.mem_toFinset.mpr hi⟩
    refine Finset.mem_image.mpr ⟨eraseVariable M ip,
      mem_shadow_iff.mpr (Multiset.erase_le _ _), ?_⟩
    rw [← hj]
    apply Subtype.ext
    change (M.val.erase i).map f = (M.val.map f).erase j.val
    rw [Multiset.map_erase_of_mem f M.val hi, hij]
  · rintro hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact mem_shadow_iff.mpr (Multiset.map_le_map (mem_shadow_iff.mp hp))

omit [Fintype β] in
theorem shadow_map_injOn (M : Sym α 6) {f : α → β}
    (hf : Set.InjOn f (M.val.toFinset : Set α)) :
    Set.InjOn (Sym.map f) (shadow M : Set (Sym α 5)) := by
  intro p hp q hq he
  have hp' : p.val.toFinset ⊆ M.val.toFinset := fun x hx =>
    Multiset.mem_toFinset.mpr (Multiset.mem_of_le (mem_shadow_iff.mp hp)
      (Multiset.mem_toFinset.mp hx))
  have hq' : q.val.toFinset ⊆ M.val.toFinset := fun x hx =>
    Multiset.mem_toFinset.mpr (Multiset.mem_of_le (mem_shadow_iff.mp hq)
      (Multiset.mem_toFinset.mp hx))
  apply Subtype.ext
  apply Multiset.ext.mpr
  intro i
  by_cases him : i ∈ M.val.toFinset
  · rw [← count_map_of_injOn hf p hp' him, ← count_map_of_injOn hf q hq' him, he]
  · exact (Multiset.count_eq_zero_of_notMem
      (fun h => him (hp' (Multiset.mem_toFinset.mpr h)))).trans
      (Multiset.count_eq_zero_of_notMem
        (fun h => him (hq' (Multiset.mem_toFinset.mpr h)))).symm

theorem shadow_sum_map_of_injOn {γ : Type*} [AddCommMonoid γ]
    (M : Sym α 6) {f : α → β} (hf : Set.InjOn f (M.val.toFinset : Set α))
    (w : Sym α 5 → γ) (w' : Sym β 5 → γ)
    (hw : ∀ q ∈ shadow M, w' (q.map f) = w q) :
    (∑ q ∈ shadow (M.map f), w' q) = ∑ q ∈ shadow M, w q := by
  rw [shadow_map_image, Finset.sum_image (shadow_map_injOn M hf)]
  exact Finset.sum_congr rfl hw

end Shadows

/-- The bijection on support labels induced by a relabelling injective there. -/
noncomputable def support_map_equiv (M : Sym α r) {f : α → β}
    (hf : Set.InjOn f (M.val.toFinset : Set α)) :
    M.val.toFinset ≃ (M.map f).val.toFinset :=
  Equiv.ofBijective
    (fun x => ⟨f x.val, Multiset.mem_toFinset.mpr
      (Multiset.mem_map_of_mem f (Multiset.mem_toFinset.mp x.property))⟩)
    ⟨fun a b hab => Subtype.ext (hf a.property b.property (congrArg Subtype.val hab)),
      fun a => by
        have ha : a.val ∈ M.val.map f := Multiset.mem_toFinset.mp a.property
        obtain ⟨x, hx, hxa⟩ := Multiset.mem_map.mp ha
        exact ⟨⟨x, Multiset.mem_toFinset.mpr hx⟩, Subtype.ext hxa⟩⟩

@[simp] theorem support_map_equiv_apply_val (M : Sym α r) {f : α → β}
    (hf : Set.InjOn f (M.val.toFinset : Set α)) (x : M.val.toFinset) :
    (support_map_equiv M hf x).val = f x.val := rfl

/-- Encode precisely the support of a nonconstant monomial, so the
encoded monomial uses every variable in its smaller ambient type. -/
theorem exists_full_support_encoding (M : Sym α (r + 1)) :
    ∃ f : α → Fin M.val.toFinset.card,
      Set.InjOn f (M.val.toFinset : Set α) ∧ (M.map f).val.toFinset = univ := by
  have hpos : 0 < M.val.toFinset.card := by
    apply Finset.card_pos.mpr
    apply Multiset.toFinset_nonempty.mpr
    intro he
    have hc := M.property
    rw [he, Multiset.card_zero] at hc
    omega
  obtain ⟨f, hf⟩ := exists_encoding M.val.toFinset le_rfl hpos
  refine ⟨f, hf, Finset.eq_univ_of_card _ ?_⟩
  have hc := Fintype.card_congr (support_map_equiv M hf)
  simpa only [Fintype.card_coe, Fintype.card_fin] using hc.symm

/-- A full-support sextic in `k` variables has one occurrence of each
variable, together with a multiset of `6-k` remaining occurrences. -/
def addFullSupport {k : ℕ} (hk : k ≤ 6) (t : Sym (Fin k) (6 - k)) : Sym (Fin k) 6 :=
  ⟨(univ : Finset (Fin k)).val + t.val, by
    rw [Multiset.card_add, ← Finset.card_def, Finset.card_univ, Fintype.card_fin, t.property]
    omega⟩

theorem exists_addFullSupport {k : ℕ} (hk : k ≤ 6) (m : Sym (Fin k) 6)
    (hm : m.val.toFinset = univ) : ∃ t, addFullSupport hk t = m := by
  have hle : (univ : Finset (Fin k)).val ≤ m.val := by
    rw [← hm]
    exact Multiset.dedup_le _
  let t : Sym (Fin k) (6 - k) :=
    ⟨m.val - (univ : Finset (Fin k)).val, by
      rw [Multiset.card_sub hle, m.property, ← Finset.card_def, Finset.card_univ,
        Fintype.card_fin]⟩
  refine ⟨t, Sym.coe_injective ?_⟩
  change (univ : Finset (Fin k)).val + (m.val - (univ : Finset (Fin k)).val) = m.val
  simpa only [add_comm] using Multiset.sub_add_cancel hle

#print axioms shadow_sum_map_of_injOn
#print axioms exists_encoding_pair
#print axioms exists_full_support_encoding
#print axioms exists_addFullSupport

end KiwiLean.Audit2_3
