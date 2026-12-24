module

public import KiwiLean.R052.Order
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sets

@[expose] public section

/-! R052. Ramsey extraction for predicates on four consecutive blocks. -/
open Finset
namespace KiwiLean.R052
variable {α : Type*} [DecidableEq α] {f : α → ℕ}

omit [DecidableEq α] in
private theorem block_disjoint {A B : Finset α} (h : Before f A B) : Disjoint A B :=
  disjoint_left.mpr fun x hx hy => (lt_irrefl _ (h x hx x hy))

/-- The length of an initial segment determines both sides of the cut. -/
private theorem cut_unique {A B A' B' : Finset α}
    (h : Before f A B) (h' : Before f A' B')
    (e : A ∪ B = A' ∪ B') (n : A.card = A'.card) : A = A' ∧ B = B' := by
  have eq : A = A' := by
    apply eq_of_subset_of_card_le _ n.ge
    intro x hx
    by_contra hn
    have xb : x ∈ B' := (mem_union.mp (e ▸ mem_union_left B hx : x ∈ A' ∪ B')).resolve_left hn
    have sub : A' ⊆ A := by
      intro y hy
      have u : y ∈ A ∪ B := e.symm ▸ mem_union_left B' hy
      exact (mem_union.mp u).resolve_right fun yb => (h x hx y yb).not_ge (h' y hy x xb).le
    exact hn (eq_of_subset_of_card_le sub n.le ▸ hx)
  subst A'
  exact ⟨rfl, by rw [← union_sdiff_cancel_left (block_disjoint h), e,
    union_sdiff_cancel_left (block_disjoint h')]⟩

private theorem before_last {A B : Finset α} {z : α}
    (hz : Before f A {z}) (hb : Before f {z} B) : Before f (A ∪ {z}) B := by
  intro x hx y hy
  rcases mem_union.mp hx with ha | hx
  · exact lt_trans (hz x ha z (mem_singleton_self _)) (hb z (mem_singleton_self _) y hy)
  · exact hb x hx y hy

private theorem prefix_card {A B : Finset α} {z : α}
    (h : Before f A B) (hz : Before f (A ∪ B) {z}) :
    (A ∪ B ∪ {z}).card = A.card + B.card + 1 := by
  rw [card_union_of_disjoint (block_disjoint hz), card_union_of_disjoint (block_disjoint h),
    card_singleton]

/-- For a fixed total size, the common length of the first two blocks
also determines the size of the final block. -/
private def entry (f : α → ℕ) (c : Finset α → Finset α → α → Finset α → Prop)
    (S : Finset α) (n : ℕ) : Prop :=
  ∃ (A B : Finset α) (z : α) (F : Finset α), A ∪ B ∪ {z} ∪ F = S ∧
    Before f A B ∧ Before f (A ∪ B) {z} ∧ Before f {z} F ∧
    A.card = n ∧ B.card = n ∧ c A B z F

private theorem entry_iff (c : Finset α → Finset α → α → Finset α → Prop)
    {A B F : Finset α} {z : α} {n : ℕ} (h : Before f A B)
    (hz : Before f (A ∪ B) {z}) (hf : Before f {z} F) (ha : A.card = n) (hb : B.card = n) :
    entry f c (A ∪ B ∪ {z} ∪ F) n ↔ c A B z F := by
  refine ⟨?_, fun hc => ⟨A,B,z,F,rfl,h,hz,hf,ha,hb,hc⟩⟩
  rintro ⟨A',B',z',F',e,h',hz',hf',ha',hb',hc⟩
  obtain ⟨ep,rfl⟩ := cut_unique (before_last hz' hf') (before_last hz hf) e
    (by rw [prefix_card h' hz',prefix_card h hz,ha',hb',ha,hb])
  obtain ⟨eab,ez⟩ := cut_unique hz' hz ep (by
    rw [card_union_of_disjoint (block_disjoint h'),card_union_of_disjoint (block_disjoint h),
      ha',hb',ha,hb])
  obtain ⟨rfl,rfl⟩ := cut_unique h' h eab (ha'.trans ha.symm)
  exact (singleton_inj.mp ez : z' = z) ▸ hc

/-- On a sufficiently large subset the predicate depends only on the block sizes. -/
theorem block_ramsey (α : Type*) [DecidableEq α] (q m : ℕ) :
    ∃ N : ℕ, ∀ (X : Finset α), N ≤ X.card → ∀ f : α → ℕ, Set.InjOn f (↑X : Set α) →
      ∀ c : Finset α → Finset α → α → Finset α → Prop,
      ∃ U ⊆ X, m ≤ U.card ∧
        ∀ (A B : Finset α) (z : α) (F A' B' : Finset α) (z' : α) (F' : Finset α),
        A ∪ B ∪ {z} ∪ F ⊆ U → A' ∪ B' ∪ {z'} ∪ F' ⊆ U →
        Before f A B → Before f (A ∪ B) {z} → Before f {z} F →
        Before f A' B' → Before f (A' ∪ B') {z'} → Before f {z'} F' →
        A.card = B.card → A.card = A'.card → A.card = B'.card → F.card = F'.card →
        A.card ≤ q → F.card ≤ q → (c A B z F ↔ c A' B' z' F') := by
  classical
  let code := Fintype.equivFin (Fin (q+1) → Prop)
  obtain ⟨N,hN⟩ := uniform_ramsey α (Fintype.card (Fin (q+1) → Prop)) (3*q+1) m
  refine ⟨N, fun X hx f _ c => ?_⟩
  let table (S : Finset α) (i : Fin (q+1)) := entry f c S i.val
  obtain ⟨U,hu,hm,hmono⟩ := hN X hx (fun S => (code (table S)).val)
    (fun S _ _ => (code (table S)).isLt.le)
  refine ⟨U,hu,hm,?_⟩
  intro A B z F A' B' z' F' hs hs' h hz hf h' hz' hf' hab ha' hb' he hq hqf
  have eq := hmono _ hs _ hs' (by
    rw [card_union_of_disjoint (block_disjoint (before_last hz hf)),
      card_union_of_disjoint (block_disjoint (before_last hz' hf')),
      prefix_card h hz, prefix_card h' hz']
    omega) (by
    rw [card_union_of_disjoint (block_disjoint (before_last hz hf)), prefix_card h hz]
    omega)
  have et := code.injective (Fin.ext eq)
  rw [← entry_iff c h hz hf rfl hab.symm, ← entry_iff c h' hz' hf' ha'.symm hb'.symm]
  exact Iff.of_eq (congrFun et ⟨A.card, Nat.lt_succ_of_le hq⟩)

end KiwiLean.R052
