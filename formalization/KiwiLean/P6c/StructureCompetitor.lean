import KiwiLean.P6c.Structure

/-! Cheap lower-bound competitors for both linear Fishburn–Trotter regimes. -/
namespace KiwiLean.P6c.Structure
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

private def before (L C : Finset V) (e : RankOrder V) : Prop :=
  ∀ x ∈ L, ∀ y ∈ C, e x < e y

variable [DecidableEq V]

/-- Force a maximum inside a lower block without disturbing the whole
block's precedence over the upper one. -/
private theorem before_charge {L C S : Finset V} {p : V}
    (hd : Disjoint L C) (hS : S ⊆ L) (hp : p ∈ S)
    (Q : RankOrder V → Prop)
    (hQ : ∀ e, rankMaximum S p e → before L C e → Q e) :
    Nat.card {e : RankOrder V // before L C e} ≤ S.card * Nat.card {e : RankOrder V // Q e} := by
  have inv : ∀ e y, y ∈ S → before L C e → before L C (rearrangeRanks e p y) := by
    intro e y hy he z hz a ha
    change e (Equiv.swap p y z) < e (Equiv.swap p y a)
    have hpa : a ≠ p := fun h ↦ disjoint_left.mp hd (hS hp) (h ▸ ha)
    have hya : a ≠ y := fun h ↦ disjoint_left.mp hd (hS hy) (h ▸ ha)
    rw [Equiv.swap_apply_of_ne_of_ne hpa hya]
    apply he _ _ _ ha
    by_cases hzp : z = p
    · subst z
      simpa using hS hy
    by_cases hzy : z = y
    · subst z
      simpa using hS hp
    rwa [Equiv.swap_apply_of_ne_of_ne hzp hzy]
  rw [← rankMaximum_factor hp (before L C) inv]
  apply Nat.mul_le_mul_left
  let f : {e : RankOrder V // rankMaximum S p e ∧ before L C e} →
      {e : RankOrder V // Q e} := fun e ↦ ⟨e.val,hQ _ e.property.1 e.property.2⟩
  exact Nat.card_le_card_of_injective f (fun _ _ h ↦ Subtype.ext
    (congrArg (fun q : {e : RankOrder V // Q e} ↦ q.val) h))

/-- The probability that every member of L precedes every member of C
is at least n^(-|C|), with no coverage hypothesis on the two blocks. -/
private theorem before_count (L C : Finset V) (hd : Disjoint L C) :
    (Fintype.card V).factorial ≤
      (Fintype.card V)^C.card * Nat.card {e : RankOrder V // before L C e} := by
  induction C using Finset.induction_on generalizing L with
  | empty =>
    let f : {e : RankOrder V // before L ∅ e} ≃ RankOrder V :=
      { toFun := Subtype.val, invFun := fun e ↦ ⟨e,by simp [before]⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [card_empty,pow_zero,one_mul,Nat.card_congr f,Nat.card_eq_fintype_card]
    exact (Fintype.card_equiv (Fintype.equivFin V)).symm.le
  | @insert x C hx ih =>
    have hdis : Disjoint (insert x L) C := by
      refine disjoint_left.mpr ?_
      intro z hz hzc
      rcases mem_insert.mp hz with rfl | hz
      · exact hx hzc
      · exact disjoint_left.mp hd hz (mem_insert_of_mem hzc)
    have hcharge := before_charge hdis (Subset.rfl : insert x L ⊆ insert x L)
        (mem_insert_self x L) (before L (insert x C)) (by
      intro e hm h z hz a ha
      rcases mem_insert.mp ha with rfl | ha
      · apply lt_of_le_of_ne (hm _ (mem_insert_of_mem hz))
        intro he
        exact disjoint_left.mp hd hz (mem_insert.mpr (Or.inl (e.injective he)))
      · exact h _ (mem_insert_of_mem hz) a ha)
    rw [card_insert_of_notMem hx,pow_succ,mul_assoc]
    exact (ih (insert x L) hdis).trans (Nat.mul_le_mul_left _
      (hcharge.trans (Nat.mul_le_mul_right _ (card_le_univ _))))

/-- The simple competitor can use any subset of the cross pairs,
and an optional star of extra leaf comparisons into a single pivot. -/
theorem star_competitor_bound [PartialOrder V] (C T : Finset V) (p : V)
    (hp : p ∈ Cᶜ) (hT : T ⊆ Cᶜ)
    (hE : ∀ x y : V, x < y → (x ∈ Cᶜ ∧ y ∈ C) ∨ (x ∈ T ∧ y = p)) :
    (Fintype.card V).factorial ≤
      (T.card+1)*(Fintype.card V)^C.card * KiwiLean.P6a.extensions V := by
  have hd : Disjoint Cᶜ C := disjoint_left.mpr (fun _ h h' ↦ mem_compl.mp h h')
  have hs : insert p T ⊆ Cᶜ := by
    intro x hx
    exact (mem_insert.mp hx).elim (fun h ↦ h.symm ▸ hp) (fun h ↦ hT h)
  have hc := before_charge hd hs (mem_insert_self p T)
    (fun e ↦ StrictMono e) (by
      intro e hm h x y hxy
      rcases hE x y hxy with ⟨hx,hy⟩ | ⟨hx,rfl⟩
      · exact h x hx y hy
      · exact lt_of_le_of_ne (hm _ (mem_insert_of_mem hx))
          (fun he ↦ hxy.ne (e.injective he)))
  rw [rankExtension_card] at hc
  rw [mul_comm (T.card+1),mul_assoc]
  exact (before_count Cᶜ C hd).trans (Nat.mul_le_mul_left _
    (hc.trans (Nat.mul_le_mul_right _ (card_insert_le _ _))))

#print axioms star_competitor_bound

/-- A partial order on the very same ground type. Only when the star is
nonempty do we need all cross pairs, to discharge transitivity. -/
theorem prescribed_bound (C T : Finset V) (p : V) (R : Finset (V × V))
    (hp : p ∈ Cᶜ) (hT : T ⊆ Cᶜ) (hpt : p ∉ T)
    (hR : R ⊆ Cᶜ ×ˢ C) (hfull : T.Nonempty → R = Cᶜ ×ˢ C) :
    ∃ O : PartialOrder V, @comparisonCount V _ O = R.card + T.card ∧
      (Fintype.card V).factorial ≤ (T.card+1)*(Fintype.card V)^C.card *
        @KiwiLean.P6a.extensions V _ _ O := by
  let E := R ∪ (T ×ˢ ({p} : Finset V))
  have he (x y : V) : (x,y) ∈ E ↔ (x,y) ∈ R ∨ (x ∈ T ∧ y=p) := by
    simp only [E,mem_union,mem_product,mem_singleton]
  have hL (x y : V) (h : (x,y) ∈ E) : x ∈ Cᶜ := by
    rcases (he x y).mp h with h | h
    · exact (mem_product.mp (hR h)).1
    · exact hT h.1
  have hirr (x : V) : (x,x) ∉ E := by
    intro hx
    rcases (he x x).mp hx with h | ⟨h,rfl⟩
    · exact mem_compl.mp (hL _ _ hx) (mem_product.mp (hR h)).2
    · exact hpt h
  have htr (x y z : V) (hxy : (x,y) ∈ E) (hyz : (y,z) ∈ E) : (x,z) ∈ E := by
    rcases (he x y).mp hxy with h | ⟨hx,hyp⟩
    · exact False.elim (mem_compl.mp (hL _ _ hyz) (mem_product.mp (hR h)).2)
    · subst y
      rcases (he p z).mp hyz with h | h
      · apply (he _ _).mpr
        left
        rw [hfull ⟨x,hx⟩]
        exact mem_product.mpr ⟨hT hx,(mem_product.mp (hR h)).2⟩
      · exact False.elim (hpt h.1)
  let O : PartialOrder V :=
    { le := fun x y ↦ x=y ∨ (x,y) ∈ E
      le_refl := fun _ ↦ Or.inl rfl
      le_trans := by
        intro x y z hxy hyz
        rcases hxy with rfl | hxy
        · exact hyz
        rcases hyz with rfl | hyz
        · exact Or.inr hxy
        · exact Or.inr (htr _ _ _ hxy hyz)
      le_antisymm := by
        intro x y hxy hyx
        rcases hxy with rfl | hxy
        · rfl
        rcases hyx with rfl | hyx
        · rfl
        · exact False.elim (hirr x (htr _ _ _ hxy hyx)) }
  let _ : PartialOrder V := O
  have hlt (x y : V) : x < y ↔ (x,y) ∈ E := by
    change ((x=y ∨ (x,y) ∈ E) ∧ ¬(y=x ∨ (y,x) ∈ E)) ↔ _
    constructor
    · exact fun h ↦ h.1.resolve_left (fun h' ↦ h.2 (Or.inl h'.symm))
    · intro h
      refine ⟨Or.inr h,?_⟩
      rintro (rfl | hyx)
      · exact hirr _ h
      · exact hirr x (htr _ _ _ h hyx)
  have heq : edges (univ : Finset V) = E := by
    ext ⟨x,y⟩
    simp [hlt]
  refine ⟨O,?_,star_competitor_bound C T p hp hT ?_⟩
  · have hd : Disjoint R (T ×ˢ ({p} : Finset V)) := by
      refine disjoint_left.mpr ?_
      rintro ⟨x,y⟩ hx hy
      have hy' : y=p := mem_singleton.mp (mem_product.mp hy).2
      exact mem_compl.mp hp (hy' ▸ (mem_product.mp (hR hx)).2)
    change comparisonCount V = _
    rw [← edges_univ,heq]
    unfold E
    rw [card_union_of_disjoint hd,card_product,
      card_singleton,mul_one]
  · intro x y hxy
    exact ((he x y).mp ((hlt x y).mp hxy)).imp (fun h ↦ mem_product.mp (hR h)) id

/-- For every admissible finite m with positive leaf count and surplus
t = m − r(n−r) < n−r (truncated subtraction), construct an actual order
with exactly m pairs. All m below the complete join are covered too. -/
theorem competitor (r m : ℕ) (hn : r < Fintype.card V)
    (hm : m < r*(Fintype.card V-r)+(Fintype.card V-r)) :
    ∃ O : PartialOrder V, @comparisonCount V _ O = m ∧
      (Fintype.card V).factorial ≤
        (m-r*(Fintype.card V-r)+1)*(Fintype.card V)^r * @KiwiLean.P6a.extensions V _ _ O := by
  obtain ⟨C,_,hc⟩ := exists_subset_card_eq (show r ≤ (univ : Finset V).card by
    rw [card_univ]; exact hn.le)
  have hl : Cᶜ.card = Fintype.card V-r := by rw [card_compl,hc]
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < Cᶜ.card by omega)
  have hcap : m-r*(Fintype.card V-r) ≤ (Cᶜ.erase p).card := by
    rw [card_erase_of_mem hp,hl]
    omega
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hcap
  have hcross : (Cᶜ ×ˢ C).card = r*(Fintype.card V-r) := by
    rw [card_product,hl,hc,mul_comm]
  obtain ⟨R,hR,hr⟩ := exists_subset_card_eq (min_le_right m (Cᶜ ×ˢ C).card)
  have hfull : T.Nonempty → R = Cᶜ ×ˢ C := by
    intro h
    have hh := card_pos.mpr h
    exact eq_of_subset_of_card_le hR (by omega)
  obtain ⟨O,ho,he⟩ := prescribed_bound C T p R hp (hT.trans (erase_subset _ _))
    (fun h ↦ notMem_erase _ _ (hT h)) hR hfull
  rw [hc,ht] at he
  exact ⟨O,by omega,he⟩

#print axioms competitor

end
end KiwiLean.P6c.Structure
