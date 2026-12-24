module

public import KiwiLean.P16a.SupportUpper
public import Mathlib.Data.Nat.Squarefree

/-! Pairing integers at primes above the square root. A singleton with no
such prime and a pair sharing one such prime each gain a unit of surplus
before charging the smaller primes. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset
open scoped Nat.Prime

/-- Prime support of a label after removing all primes above the square root. -/
def pairSupport (n : ℕ) (B : Finset ℕ) :=
  B.biUnion Nat.primeFactors ∩ Nat.primesLE n.sqrt

lemma pairSupport_subset (n : ℕ) (B : Finset ℕ) :
    pairSupport n B ⊆ Nat.primesLE n.sqrt := inter_subset_right

/-- A family of disjoint labels, each containing one or two original terms. -/
structure PairFamily (A : Finset ℕ) (n : ℕ) (S : Finset (Finset ℕ)) : Prop where
  count : A.card ≤ (A.biUnion Nat.primeFactors \ Nat.primesLE n.sqrt).card + 2 * S.card
  sub : ∀ B ∈ S, B ⊆ A
  disj : (S : Set (Finset ℕ)).PairwiseDisjoint id
  size : ∀ B ∈ S, B.card ≤ 2
  gain : ∀ B ∈ S, (B.biUnion Nat.primeFactors \ Nat.primesLE n.sqrt).card + 1 ≤ B.card
  prod : ∀ B ∈ S, (∏ p ∈ pairSupport n B, p) ≤ n

variable {A B : Finset ℕ} {S T : Finset (Finset ℕ)} {n t x p : ℕ}

/-- The product of the small prime factors of a term with a huge prime
is at most the square root cutoff. -/
private lemma small_prod (hx : x ∈ Icc 1 n) (hp : p ∈ x.primeFactors) (hp' : n.sqrt < p) :
    (∏ q ∈ x.primeFactors ∩ Nat.primesLE n.sqrt, q) ≤ n.sqrt := by
  let D := x.primeFactors ∩ Nat.primesLE n.sqrt
  have hn : p ∉ D := fun h => hp'.not_ge (Nat.le_of_mem_primesLE (mem_inter.mp h).2)
  have he := prod_dvd_prod_of_subset (insert p D) x.primeFactors id
    (insert_subset hp inter_subset_left)
  rw [prod_insert hn] at he
  have h := (Nat.le_of_dvd (mem_Icc.mp hx).1 (he.trans x.prod_primeFactors_dvd)).trans
    (mem_Icc.mp hx).2
  by_contra! hgt
  exact (Nat.lt_succ_sqrt n).not_ge ((Nat.mul_le_mul hp' hgt).trans h)

private lemma huge_eq (hx : x ∈ Icc 1 n) (hp : p ∈ x.primeFactors) (hp' : n.sqrt < p) :
    x.primeFactors \ Nat.primesLE n.sqrt = {p} := by
  refine Subset.antisymm (fun q hq => ?_) (singleton_subset_iff.mpr (mem_sdiff.mpr
    ⟨hp, fun h => hp'.not_ge (Nat.le_of_mem_primesLE h)⟩))
  obtain ⟨hq, hq'⟩ := mem_sdiff.mp hq
  exact mem_singleton.mpr (unique_large_factor (mem_Icc.mp hx).2 hq hp
    (lt_of_not_ge fun h => hq' (Nat.mem_primesLE.mpr ⟨h,Nat.prime_of_mem_primeFactors hq⟩)) hp')

/-- Unless all terms can be charged injectively to huge primes,
one can remove a singleton or a pair. -/
private lemma pick_label (hA : A ⊆ Icc 1 n)
    (hc : (A.biUnion Nat.primeFactors \ Nat.primesLE n.sqrt).card < A.card) :
    ∃ B ⊆ A, B.card ≤ 2 ∧
      (B.biUnion Nat.primeFactors \ Nat.primesLE n.sqrt).card + 1 ≤ B.card ∧
      (∏ p ∈ pairSupport n B, p) ≤ n := by
  by_cases hs : ∃ x ∈ A, x.primeFactors ⊆ Nat.primesLE n.sqrt
  · obtain ⟨x, hx, hsmall⟩ := hs
    refine ⟨{x}, singleton_subset_iff.mpr hx, by simp, ?_, ?_⟩
    · simp [sdiff_eq_empty_iff_subset.mpr hsmall]
    · rw [pairSupport, singleton_biUnion, inter_eq_left.mpr hsmall]
      exact (Nat.le_of_dvd (mem_Icc.mp (hA hx)).1 x.prod_primeFactors_dvd).trans
        (mem_Icc.mp (hA hx)).2
  have has (x) (hx : x ∈ A) : ∃ p ∈ x.primeFactors, n.sqrt < p := by
    obtain ⟨p,hp,hp'⟩ := not_subset.mp (show ¬ x.primeFactors ⊆ Nat.primesLE n.sqrt
      from fun h => hs ⟨x,hx,h⟩)
    exact ⟨p,hp,lt_of_not_ge fun h => hp' (Nat.mem_primesLE.mpr
      ⟨h,Nat.prime_of_mem_primeFactors hp⟩)⟩
  choose! f hf hf' using has
  have him : A.image f ⊆ A.biUnion Nat.primeFactors \ Nat.primesLE n.sqrt := by
    rw [image_subset_iff]
    exact fun x hx => mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,hx,hf x hx⟩,
      fun h => (hf' x hx).not_ge (Nat.le_of_mem_primesLE h)⟩
  obtain ⟨x,hx,y,hy,hne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    ((card_le_card him).trans_lt hc) (f := f) (fun x hx => mem_image_of_mem f hx)
  refine ⟨{x,y}, insert_subset hx (singleton_subset_iff.mpr hy), (card_pair hne).le, ?_, ?_⟩
  · rw [biUnion_insert, singleton_biUnion, union_sdiff_distrib,
      huge_eq (hA hx) (hf x hx) (hf' x hx), huge_eq (hA hy) (hf y hy) (hf' y hy),
      he, union_idempotent, card_singleton, card_pair hne]
  · rw [pairSupport, biUnion_insert, singleton_biUnion, union_inter_distrib_right]
    have hpos : 0 < ∏ p ∈ (x.primeFactors ∩ Nat.primesLE n.sqrt) ∩
        (y.primeFactors ∩ Nat.primesLE n.sqrt), p :=
      prod_pos fun p hp => (Nat.prime_of_mem_primeFactors (mem_inter.mp (mem_inter.mp hp).1).1).pos
    exact (Nat.le_mul_of_pos_right _ hpos).trans (prod_union_inter.le.trans
      ((Nat.mul_le_mul (small_prod (hA hx) (hf x hx) (hf' x hx))
        (small_prod (hA hy) (hf y hy) (hf' y hy))).trans (Nat.sqrt_le n)))

/-- Pair repeatedly until the unused terms admit distinct huge primes.
The count charges only huge primes that occur in the input family. -/
theorem exists_pairs (hA : A ⊆ Icc 1 n) : ∃ S, PairFamily A n S := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases le_or_gt A.card (A.biUnion Nat.primeFactors \ Nat.primesLE n.sqrt).card with hc | hc
    · exact ⟨∅, by constructor <;> simp [hc]⟩
    obtain ⟨B,hB,hsize,hgain,hprod⟩ := pick_label hA hc
    have hne : B.Nonempty := card_pos.mp (by omega)
    obtain ⟨S,hS⟩ := ih (A \ B) (sdiff_ssubset hB hne) (sdiff_subset.trans hA)
    have hnew : B ∉ S := by
      intro h
      obtain ⟨x,hx⟩ := hne
      exact (mem_sdiff.mp (hS.sub B h hx)).2 hx
    refine ⟨insert B S, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hsmall : (A \ B).biUnion Nat.primeFactors \ Nat.primesLE n.sqrt ⊆
          A.biUnion Nat.primeFactors \ Nat.primesLE n.sqrt := by
        intro p hp
        obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
        obtain ⟨x,hx,hm⟩ := mem_biUnion.mp hp
        exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,(mem_sdiff.mp hx).1,hm⟩,hp'⟩
      have := card_le_card hsmall
      have := card_sdiff_add_card_eq_card hB
      have := hS.count
      rw [card_insert_of_notMem hnew]
      omega
    · rw [forall_mem_insert]
      exact ⟨hB, fun D hD => (hS.sub D hD).trans sdiff_subset⟩
    · rw [coe_insert, Set.pairwiseDisjoint_insert]
      exact ⟨hS.disj, fun D hD _ => disjoint_sdiff.mono_right (hS.sub D hD)⟩
    · rw [forall_mem_insert]
      exact ⟨hsize, hS.size⟩
    · rw [forall_mem_insert]
      exact ⟨hgain, hS.gain⟩
    · rw [forall_mem_insert]
      exact ⟨hprod, hS.prod⟩

namespace PairFamily

lemma count_excess (H : PairFamily A n S) (hA : A ⊆ Icc 1 n) (ha : A.card = π n + t) :
    t ≤ 2 * S.card := by
  have sub : A.biUnion Nat.primeFactors \ Nat.primesLE n.sqrt ⊆ Nat.primesLE n :=
    sdiff_subset.trans (biUnion_subset.mpr fun _ hx => primeFactors_subset hA hx)
  have := (card_le_card sub).trans_eq (Nat.primesLE_card_eq_primeCounting n)
  have := H.count
  omega

/-- Each selected label contributes one term beyond the cost of the huge
primes, even before accounting for any coincidences between those primes. -/
theorem lift_union (H : PairFamily A n S) (hT : T ⊆ S) :
    T.biUnion id ⊆ A ∧ (T.biUnion id).card ≤ 2 * T.card ∧
      ((T.biUnion id).biUnion Nat.primeFactors \ Nat.primesLE n.sqrt).card + T.card ≤
        (T.biUnion id).card := by
  have hd : (T : Set (Finset ℕ)).PairwiseDisjoint id :=
    fun _ hi _ hj => H.disj (hT hi) (hT hj)
  have hcard : (T.biUnion id).card = ∑ B ∈ T, B.card := card_biUnion hd
  refine ⟨biUnion_subset.mpr (fun B hB => H.sub B (hT hB)), ?_, ?_⟩
  · rw [hcard, Nat.mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun B hB => H.size B (hT hB)
  · let huge (B : Finset ℕ) := B.biUnion Nat.primeFactors \ Nat.primesLE n.sqrt
    have hsub : huge (T.biUnion id) ⊆ T.biUnion huge := by
      intro p hp
      obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
      obtain ⟨x,hx,hp⟩ := mem_biUnion.mp hp
      obtain ⟨B,hB,hx⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨B,hB,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,hx,hp⟩,hp'⟩⟩
    have hgain : (∑ B ∈ T, ((huge B).card + 1)) ≤ ∑ B ∈ T, B.card :=
      sum_le_sum fun B hB => H.gain B (hT hB)
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← hcard] at hgain
    exact (Nat.add_le_add_right ((card_le_card hsub).trans card_biUnion_le) _).trans hgain

/-- Lift an arbitrary chosen subfamily while preserving its surplus
over the union of the small supports. -/
theorem lift (H : PairFamily A n S) (hT : T ⊆ S) :
    ∃ X ⊆ A, X.card ≤ 2 * T.card ∧
      (X.biUnion Nat.primeFactors).card + T.card ≤ X.card + (T.biUnion (pairSupport n)).card := by
  obtain ⟨hsub,hsize,hgain⟩ := H.lift_union hT
  let X := T.biUnion id
  refine ⟨X,hsub,hsize,?_⟩
  have hsmall : X.biUnion Nat.primeFactors ∩ Nat.primesLE n.sqrt ⊆ T.biUnion (pairSupport n) := by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_inter.mp hp
    obtain ⟨x,hx,hp⟩ := mem_biUnion.mp hp
    obtain ⟨B,hB,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨B,hB,mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,hx,hp⟩,hp'⟩⟩
  have := card_le_card hsmall
  have := card_inter_add_card_sdiff (X.biUnion Nat.primeFactors) (Nat.primesLE n.sqrt)
  unfold X at *
  omega

end PairFamily
end KiwiLean.P16a
