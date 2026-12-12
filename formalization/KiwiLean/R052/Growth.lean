module

public import Mathlib.Tactic.Ring
public import KiwiLean.R052.Ramsey
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! R052. A deletion estimate for the cardinality of a finite hull.
If all vertex deletions cost the same, their common cost is bounded
by counting how many deletions can destroy a single point. -/
open Finset
namespace KiwiLean.R052
variable {α : Type*} [DecidableEq α]

/-- Closure inside a fixed ambient set, with Carathéodory number at most q. -/
structure Hull (P : Finset α) (q : ℕ) where
  cl : Finset α → Finset α
  ext : ∀ {S}, S ⊆ P → S ⊆ cl S
  mono : Monotone cl
  inside : ∀ S, cl S ⊆ P
  trans : ∀ {A B}, A ⊆ cl B → cl A ⊆ cl B
  small : ∀ S, ∀ y ∈ cl S, ∃ T ⊆ S, T.card ≤ q ∧ y ∈ cl T

variable {P : Finset α} {q : ℕ} (H : Hull P q)

def Growth (X : Finset α) (r C : ℕ) :=
  ∀ S ⊆ X, S.Nonempty → (H.cl S).card ≤ C * S.card ^ r

/-- A point can disappear under at most q deletions. Uniform hull counts turn
this average bound into a bound for every deletion. -/
theorem deletion {X : Finset α} {l r C : ℕ} (g : Growth H X (r+1) C)
    (u : Uniform (fun T => (H.cl T).card) X l)
    (S : Finset α) (hs : S ⊆ X) (hl : S.card ≤ l) (x : α) (hx : x ∈ S) :
    (H.cl S).card ≤ (H.cl (S.erase x)).card + q*C*S.card^r := by
  let D (z : α) := H.cl S \ H.cl (S.erase z)
  have cost (z : α) (hz : z ∈ S) : (D z).card = (D x).card := by
    have eq := u _ ((erase_subset z S).trans hs) _ ((erase_subset x S).trans hs)
      (by rw [card_erase_of_mem hz,card_erase_of_mem hx]) (card_erase_le.trans hl)
    simp only [D,card_sdiff_of_subset (H.mono (erase_subset _ S)),eq]
  have budget (y : α) (hy : y ∈ H.cl S) : (∑ z ∈ S, if y ∈ D z then 1 else 0) ≤ q := by
    obtain ⟨T,ht,hq,hmem⟩ := H.small S y hy
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    apply le_trans _ hq
    apply card_le_card
    intro z hz
    by_contra hn
    have sub : T ⊆ S.erase z := fun a ha =>
      mem_erase.mpr ⟨fun h => hn (h ▸ ha),ht ha⟩
    exact (mem_sdiff.mp (mem_filter.mp hz).2).2 (H.mono sub hmem)
  have b : S.card * (D x).card ≤ S.card * (q*C*S.card^r) := calc
    _ = ∑ z ∈ S, (D z).card := by rw [sum_congr rfl cost]; simp
    _ = ∑ z ∈ S, ∑ y ∈ H.cl S, if y ∈ D z then 1 else 0 := by
      apply sum_congr rfl
      intro z _
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      congr 1
      ext y
      simp only [mem_filter, D, mem_sdiff, and_self_left]
    _ ≤ (H.cl S).card * q := by
      rw [sum_comm]
      simpa using sum_le_sum budget
    _ ≤ C * S.card^(r+1) * q := Nat.mul_le_mul_right q (g S hs ⟨x,hx⟩)
    _ = _ := by rw [pow_succ]; ring
  have hc := Nat.le_of_mul_le_mul_left b (card_pos.mpr ⟨x,hx⟩)
  dsimp only [D] at hc
  rw [card_sdiff_of_subset (H.mono (erase_subset _ S))] at hc
  omega

theorem remove_block {X : Finset α} {l r C : ℕ} (g : Growth H X (r+1) C)
    (u : Uniform (fun T => (H.cl T).card) X l)
    (F B : Finset α) (hs : F ∪ B ⊆ X) (hl : (F ∪ B).card ≤ l) :
    (H.cl (F ∪ B)).card ≤ (H.cl B).card + F.card * (q*C*(F.card+B.card)^r) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert x F hx ih =>
    rw [insert_union] at hs hl ⊢
    obtain ⟨_,hsub⟩ := insert_subset_iff.mp hs
    have prev := ih hsub ((card_le_card (subset_insert x _)).trans hl)
    have h := deletion H g u _ hs hl x (mem_insert_self ..)
    have sub : (insert x (F ∪ B)).erase x ⊆ F ∪ B := by
      intro y hy
      exact (mem_insert.mp (mem_erase.mp hy).2).resolve_left (mem_erase.mp hy).1
    have hb : (insert x (F ∪ B)).card ≤ (insert x F).card + B.card := by
      rw [← insert_union]; exact card_union_le ..
    have hc := card_le_card (H.mono sub)
    rw [card_insert_of_notMem hx] at hb ⊢
    have hpow := Nat.pow_le_pow_left hb r
    have hp := Nat.mul_le_mul_left (q*C) hpow
    have hm := Nat.mul_le_mul_left F.card (Nat.mul_le_mul_left (q*C)
      (Nat.pow_le_pow_left (show F.card+B.card ≤ F.card+1+B.card by omega) r))
    rw [Nat.succ_mul]
    omega

/-- Points generated from a fixed set of anchors and at most two points
of a block, which lie outside the hull of the block. -/
noncomputable def escaped (F A : Finset α) : Finset α := by
  classical
  exact P.filter fun y => y ∉ H.cl A ∧ ∃ T ⊆ A, T.card ≤ 2 ∧ y ∈ H.cl (F ∪ T)

theorem mem_escaped {F A : Finset α} {y : α} : y ∈ escaped H F A ↔
    y ∈ P ∧ y ∉ H.cl A ∧ ∃ T ⊆ A, T.card ≤ 2 ∧ y ∈ H.cl (F ∪ T) := by
  classical
  exact mem_filter

/-- Removing the anchors loses the entire hull of Y, and the same argument
applies to each subset using only its own witnesses. -/
theorem growth_drop_of_witnesses {w : ℕ} {X : Finset α} {l r C : ℕ} (g : Growth H X (r+1) C)
    (u : Uniform (fun T => (H.cl T).card) X l)
    {F A : Finset α} (hf : F.card ≤ q) (hs : F ∪ A ⊆ X)
    {Y : Finset α} (hy : ∀ y ∈ Y, ∃ T ⊆ A, T.card ≤ w ∧ y ∈ H.cl (F ∪ T))
    (sep : Disjoint (H.cl Y) (H.cl A)) (hl : q + w*Y.card ≤ l) :
    Growth H Y r (q*(q*C*(q+w)^r)) := by
  classical
  intro S hS pos
  have pick : ∀ y : S, ∃ T ⊆ A, T.card ≤ w ∧ y.val ∈ H.cl (F ∪ T) :=
    fun y => hy _ (hS y.property)
  choose T ht hb hm using pick
  let B := univ.biUnion T
  have sub : B ⊆ A := biUnion_subset.mpr fun y _ => ht y
  have bc : B.card ≤ w*S.card := calc
    _ ≤ ∑ y : S, (T y).card := card_biUnion_le
    _ ≤ ∑ _y : S, w := sum_le_sum (fun y _ => hb y)
    _ = _ := by simp [Nat.mul_comm]
  have inBig : S ⊆ H.cl (F ∪ B) := by
    intro x hx
    let y : S := ⟨x,hx⟩
    exact H.mono (union_subset_union Subset.rfl (subset_biUnion_of_mem T (mem_univ y))) (hm y)
  have size := Nat.mul_le_mul_left w (card_le_card hS)
  have unionSize := card_union_le F B
  have rem := remove_block H g u F B ((union_subset_union Subset.rfl sub).trans hs) (by omega)
  have left : (H.cl S).card + (H.cl B).card ≤ (H.cl (F ∪ B)).card := by
    have dis : Disjoint (H.cl S) (H.cl B) := by
      -- This requires separation of the whole new hull from the old block.
      exact disjoint_of_subset_right (H.mono sub) (disjoint_of_subset_left (H.mono hS) sep)
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset (H.trans inBig) (H.mono subset_union_right))
  have p := card_pos.mpr pos
  have cmp : F.card+B.card ≤ (q+w)*S.card := by
    rw [Nat.add_mul]
    have := Nat.mul_le_mul_left q p
    omega
  calc
    _ ≤ F.card * (q*C*(F.card+B.card)^r) := by omega
    _ ≤ q * (q*C*((q+w)*S.card)^r) :=
      Nat.mul_le_mul hf (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cmp _))
    _ = _ := by rw [mul_pow]; ring

theorem growth_drop {X : Finset α} {l r C : ℕ} (g : Growth H X (r+1) C)
    (u : Uniform (fun T => (H.cl T).card) X l)
    {F A : Finset α} (hf : F.card ≤ q) (hs : F ∪ A ⊆ X)
    {Y : Finset α} (hy : Y ⊆ escaped H F A) (sep : Disjoint (H.cl Y) (H.cl A)) (hl : q + 2*Y.card ≤ l) :
    Growth H Y r (q*(q*C*(q+2)^r)) := by
  exact growth_drop_of_witnesses H g u hf hs
    (fun _ h => ((mem_escaped H).mp (hy h)).2.2) sep hl

end KiwiLean.R052
