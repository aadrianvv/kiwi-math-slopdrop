module

public import KiwiLean.P16a.QuantileDiscardBasic
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Nat.Squarefree

/-! A family with one distinguished prime per integer. Reserve one
representative of each prime and group the other integers by their
remaining supports and those of their representatives. -/
@[expose] public section
namespace KiwiLean.P16a.QuantileOne
open Finset
open scoped Nat.Prime

variable {A T : Finset ℕ} {R n : ℕ}

/-- If there are many different labels, keep just over half the target
number. Otherwise all the labels fit and the original family suffices. -/
private lemma pick_labels (p : ℕ → ℕ) (ht : R < T.card) :
    ∃ Q ⊆ T.image p, Q.card ≤ R/2 + 1 ∧ R < (T.filter fun x => p x ∈ Q).card + Q.card := by
  rcases le_total (T.image p).card (R/2+1) with h | h
  · refine ⟨_, Subset.rfl, h, ?_⟩
    rw [filter_true_of_mem (fun x hx => mem_image_of_mem p hx)]
    omega
  obtain ⟨Q,hQ,hq⟩ := exists_subset_card_eq h
  refine ⟨Q,hQ,hq.le,?_⟩
  have hh : Q.card ≤ (T.filter fun x => p x ∈ Q).card := by
    refine card_le_card_of_surjOn p ?_
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hQ hz)
    exact ⟨x,mem_filter.mpr ⟨hx,hz⟩,rfl⟩
  omega

/-- Count supports using their squarefree products. Prime powers do not
affect the label count. -/
lemma support_count {S : ℕ → Finset ℕ} {K : ℕ}
    (hp : ∀ x ∈ A, ∀ z ∈ S x, z.Prime) (hb : ∀ x ∈ A, ∏ z ∈ S x, z ≤ K) :
    (A.image S).card ≤ K := by
  have hs : A.image S ⊆ (Icc 1 K).image Nat.primeFactors := by
    intro T ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    refine mem_image.mpr ⟨∏ z ∈ S x, z, mem_Icc.mpr ⟨?_, hb x hx⟩,
      Nat.primeFactors_prod (hp x hx)⟩
    exact prod_pos fun z hz => (hp x hx z hz).pos
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using (card_le_card hs).trans card_image_le

/-- The nonrepresentatives and the representatives with the chosen
labels are disjoint, even if several nonrepresentatives have the same label. -/
lemma finite (p : ℕ → ℕ) (S : ℕ → Finset ℕ)
    (hp : ∀ x ∈ A, p x ∈ Nat.primesLE n)
    (hs : ∀ x ∈ A, ∀ z ∈ S x, z.Prime)
    (hcover : ∀ x ∈ A, x.primeFactors ⊆ insert (p x) (S x))
    (hsize : ∀ x ∈ A, 4*(S x).card + 2 ≤ R)
    (hcnt : π n + (A.image S).card ^ 2 * R < A.card) :
    ∃ P : Finset ℕ, P.card ≤ R ∧ (∀ z ∈ P, z.Prime) ∧
      R < #{x ∈ A | x.primeFactors ⊆ P} := by
  have hrep : ∀ z ∈ A.image p, ∃ y ∈ A, p y = z := fun _ hz => mem_image.mp hz
  choose! r hr he using hrep
  let B := (A.image p).image r
  have hb : B.card ≤ π n := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact card_image_le.trans (card_le_card (image_subset_iff.mpr hp))
  let key (x : ℕ) := (S x, S (r (p x)))
  have hkey : ∀ x ∈ A \ B, key x ∈ A.image S ×ˢ A.image S := by
    intro x hx
    have h := (mem_sdiff.mp hx).1
    exact mem_product.mpr ⟨mem_image_of_mem S h, mem_image_of_mem S (hr _ (mem_image_of_mem p h))⟩
  obtain ⟨⟨U,W⟩,huw,hT⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (n := R) hkey (by
    rw [card_product, ← sq]
    have := card_le_card_sdiff_add_card (s := A) (t := B)
    omega)
  let T := (A \ B).filter fun x => key x = (U,W)
  have hta : T ⊆ A := (filter_subset _ _).trans sdiff_subset
  have htw (x : ℕ) (hx : x ∈ T) : S x = U ∧ S (r (p x)) = W :=
    Prod.mk.inj (mem_filter.mp hx).2
  obtain ⟨Q,hQ,hq,hcard⟩ := pick_labels (T := T) p hT
  have hqa : Q ⊆ A.image p := hQ.trans (image_mono p hta)
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (mem_product.mp huw).1
  obtain ⟨w,hw,rfl⟩ := mem_image.mp (mem_product.mp huw).2
  let P := Q ∪ S u ∪ S w
  refine ⟨P,?_,?_,?_⟩
  · have := hsize u hu
    have := hsize w hw
    have := card_union_le Q (S u)
    have := card_union_le (Q ∪ S u) (S w)
    unfold P
    omega
  · intro z hz
    rcases mem_union.mp hz with hz | hz
    · rcases mem_union.mp hz with hz | hz
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp (hqa hz)
        exact Nat.prime_of_mem_primesLE (hp x hx)
      exact hs u hu z hz
    exact hs w hw z hz
  let D := T.filter fun x => p x ∈ Q
  have hd : Disjoint D (Q.image r) := by
    refine disjoint_left.mpr fun x hx hx' => ?_
    exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hx).1).1).2 (image_mono r hqa hx')
  have hi : Set.InjOn r (Q : Set ℕ) := by
    intro z hz y hy hzy
    exact (he _ (hqa hz)).symm.trans ((congrArg p hzy).trans (he _ (hqa hy)))
  have sub : D ∪ Q.image r ⊆ A.filter fun x => x.primeFactors ⊆ P := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨hxt,hxq⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨hta hxt, (hcover x (hta hxt)).trans ?_⟩
      rw [(htw x hxt).1]
      exact (insert_subset (mem_union_left _ hxq) subset_union_right).trans subset_union_left
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    have hra := hr z (hqa hz)
    refine mem_filter.mpr ⟨hra, (hcover _ hra).trans ?_⟩
    rw [he z (hqa hz)]
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (hQ hz)
    rw [(htw y hy).2]
    exact insert_subset (mem_union_left _ (mem_union_left _ hz)) subset_union_right
  refine lt_of_lt_of_le ?_ (card_le_card sub)
  rw [card_union_of_disjoint hd, card_image_of_injOn hi]
  exact hcard

end KiwiLean.P16a.QuantileOne
