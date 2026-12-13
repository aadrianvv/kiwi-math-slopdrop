module

public import KiwiLean.P16a.SupportUpper
public import KiwiLean.P16a.BicycleTree
public import Mathlib.Data.Nat.Squarefree

/-! Encoding the middle exponent regime by a labelled graph on the primes
above U. Integers with a single such prime are represented by loops. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset Bicycle
open scoped Nat.Prime

variable {A B : Finset ℕ} {a b : ℕ → ℕ} {n U u x p : ℕ}

/-- The two large factors of a label, with repetition for terminal labels. -/
structure MiddleGraph (A : Finset ℕ) (n U : ℕ) (a b : ℕ → ℕ) : Prop where
  bound : A ⊆ Icc 1 n
  cutoff : U ≤ n.sqrt
  eq : ∀ x ∈ A, x.primeFactors \ Nat.primesLE U = {a x,b x}
  ordinary : ∀ x ∈ A, a x ≠ b x →
    x.primeFactors ∩ Nat.primesLE U ⊆ Nat.primesLE (n/U^2)
  terminal : ∀ x ∈ A, a x = b x →
    (∏ p ∈ x.primeFactors ∩ Nat.primesLE U, p) ≤ n/(U+1)

private lemma above (hp : p ∈ x.primeFactors \ Nat.primesLE U) : U < p := by
  obtain ⟨hp, hu⟩ := mem_sdiff.mp hp
  exact lt_of_not_ge fun h => hu (Nat.mem_primesLE.mpr ⟨h,Nat.prime_of_mem_primeFactors hp⟩)

/-- The product of any three distinct prime factors is bounded by the label. -/
private lemma three_factors {q r : ℕ} (hx : x ∈ Icc 1 n)
    (hp : p ∈ x.primeFactors) (hq : q ∈ x.primeFactors) (hr : r ∈ x.primeFactors)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) : p * (q * r) ≤ n := by
  have hd := prod_dvd_prod_of_subset {p,q,r} x.primeFactors id
    (insert_subset hp (insert_subset hq (singleton_subset_iff.mpr hr)))
  simp [hpq,hpr,hqr] at hd
  exact (Nat.le_of_dvd (mem_Icc.mp hx).1 (hd.trans x.prod_primeFactors_dvd)).trans
    (mem_Icc.mp hx).2

private lemma large_card (hx : x ∈ Icc 1 n) (hn : n ≤ U^3) :
    (x.primeFactors \ Nat.primesLE U).card ≤ 2 := by
  by_contra! h
  obtain ⟨p,hp,q,hq,r,hr,hpq,hpr,hqr⟩ := two_lt_card.mp h
  have ht := three_factors hx (mem_sdiff.mp hp).1 (mem_sdiff.mp hq).1 (mem_sdiff.mp hr).1
    hpq hpr hqr
  have hl := Nat.mul_le_mul (above hp) (Nat.mul_le_mul (above hq) (above hr))
  exact (Nat.pow_lt_pow_left (Nat.lt_succ_self U) (by decide : 3 ≠ 0)).not_ge
    (by rw [pow_succ, sq, Nat.mul_assoc]; exact hl.trans (ht.trans hn))

/-- The remaining support costs at most n divided by the product of the
large primes. -/
private lemma remaining_prod (hx : x ∈ Icc 1 n) (U : ℕ) :
    (∏ p ∈ x.primeFactors ∩ Nat.primesLE U, p) *
      (∏ p ∈ x.primeFactors \ Nat.primesLE U, p) ≤ n := by
  rw [prod_inter_mul_prod_sdiff]
  exact (Nat.le_of_dvd (mem_Icc.mp hx).1 x.prod_primeFactors_dvd).trans (mem_Icc.mp hx).2

theorem exists_middle_graph (hA : A ⊆ Icc 1 n) (hu : U ≤ n.sqrt) (hn : n ≤ U^3)
    (hne : ∀ x ∈ A, (x.primeFactors \ Nat.primesLE U).Nonempty) :
    ∃ a b : ℕ → ℕ, MiddleGraph A n U a b := by
  have ends (x) (hx : x ∈ A) : ∃ p q, x.primeFactors \ Nat.primesLE U = {p,q} := by
    have hc := large_card (hA hx) hn
    have hp := card_pos.mpr (hne x hx)
    rcases le_or_gt (x.primeFactors \ Nat.primesLE U).card 1 with h | h
    · obtain ⟨p,hp⟩ := card_eq_one.mp (le_antisymm h hp)
      exact ⟨p,p,by simpa using hp⟩
    · obtain ⟨p,q,_,he⟩ := card_eq_two.mp (le_antisymm hc h)
      exact ⟨p,q,he⟩
  choose! a b he using ends
  have hl (x) (hx : x ∈ A) : a x ∈ x.primeFactors \ Nat.primesLE U := by
    rw [he x hx]
    exact mem_insert_self ..
  have hr (x) (hx : x ∈ A) : b x ∈ x.primeFactors \ Nat.primesLE U := by
    rw [he x hx]
    exact mem_insert_of_mem (mem_singleton_self _)
  have hpos (x) (hx : x ∈ A) : 0 < U := by
    by_contra! h
    have := (mem_Icc.mp (hA hx)).1
    have := (mem_Icc.mp (hA hx)).2
    rw [show U = 0 by omega, zero_pow (by decide : 3 ≠ 0)] at hn
    omega
  refine ⟨a,b,hA,hu,he,?_,?_⟩
  · intro x hx hab p hp
    obtain ⟨hp,hp'⟩ := mem_inter.mp hp
    have h₁ := hl x hx
    have h₂ := hr x hx
    have hle := Nat.le_of_mem_primesLE hp'
    have hprod := three_factors (hA hx) hp (mem_sdiff.mp h₁).1 (mem_sdiff.mp h₂).1
      (hle.trans_lt (above h₁)).ne (hle.trans_lt (above h₂)).ne hab
    refine Nat.mem_primesLE.mpr ⟨(Nat.le_div_iff_mul_le (pow_pos (hpos x hx) 2)).mpr ?_,
      Nat.prime_of_mem_primeFactors hp⟩
    rw [sq]
    exact (Nat.mul_le_mul_left p (Nat.mul_le_mul (above h₁).le (above h₂).le)).trans hprod
  · intro x hx hab
    have hprod := remaining_prod (hA hx) U
    rw [he x hx, hab, insert_eq_of_mem (mem_singleton_self _), prod_singleton] at hprod
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos U)).mpr
      ((Nat.mul_le_mul_left _ (above (hr x hx))).trans hprod)

namespace MiddleGraph

/-- All large factors of a subfamily are exactly its graph vertices. -/
theorem vertices_eq (H : MiddleGraph A n U a b) (hB : B ⊆ A) :
    vertices a b B = B.biUnion Nat.primeFactors \ Nat.primesLE U := by
  ext p
  rw [mem_vertices]
  constructor
  · rintro ⟨x,hx,hp⟩
    have hm : p ∈ x.primeFactors \ Nat.primesLE U := by
      rw [H.eq x (hB hx)]
      simpa only [mem_insert, mem_singleton, eq_comm] using hp
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hm
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨x,hx,h₁⟩,h₂⟩
  · intro hp
    obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
    obtain ⟨x,hx,hq⟩ := mem_biUnion.mp hp
    refine ⟨x,hx,?_⟩
    have hm : p ∈ x.primeFactors \ Nat.primesLE U := mem_sdiff.mpr ⟨hq,hp'⟩
    rw [H.eq x (hB hx)] at hm
    simpa only [mem_insert, mem_singleton, eq_comm] using hm

/-- In a minimal family of prescribed excess, deleting a label cannot
remove any vertex. In particular every vertex has two distinct labels. -/
theorem degree_two (hex : (vertices a b B).card + u ≤ B.card)
    (hmin : ∀ T ⊂ B, T.card < (vertices a b T).card + u)
    (p : ℕ) (hp : p ∈ vertices a b B) :
    2 ≤ (incident a b B {p}).card := by
  obtain ⟨x,hx,hxp⟩ := (mem_vertices a b).mp hp
  have hp' : p ∈ vertices a b (B.erase x) := by
    by_contra hn
    have hsub : vertices a b (B.erase x) ⊂ vertices a b B :=
      (ssubset_iff_of_subset (vertices_mono a b (erase_subset _ _))).mpr ⟨p,hp,hn⟩
    have := card_lt_card hsub
    have := hmin _ (erase_ssubset hx)
    have := card_erase_add_one hx
    omega
  obtain ⟨y,hy,hyp⟩ := (mem_vertices a b).mp hp'
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  exact one_lt_card.mpr ⟨y,mem_filter.mpr ⟨hy,by simpa only [mem_singleton] using hyp⟩,
    x,mem_filter.mpr ⟨hx,by simpa only [mem_singleton] using hxp⟩,hne⟩

private lemma factor (H : MiddleGraph A n U a b) (hB : B ⊆ A)
    (hx : x ∈ incident a b B {p}) : p ∈ x.primeFactors := by
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  suffices p ∈ x.primeFactors \ Nat.primesLE U from (mem_sdiff.mp this).1
  rw [H.eq x (hB hx)]
  simpa only [mem_insert, mem_singleton, eq_comm] using hp

/-- Incident label sets for distinct huge primes are disjoint, since
their product would exceed n. -/
theorem huge_count (H : MiddleGraph A n U a b) (hB : B ⊆ A)
    (hdeg : ∀ p ∈ vertices a b B, 2 ≤ (incident a b B {p}).card) :
    2 * (vertices a b B \ Nat.primesLE n.sqrt).card ≤ B.card := by
  let R := vertices a b B \ Nat.primesLE n.sqrt
  let I (p : ℕ) := incident a b B {p}
  have gt (p) (hp : p ∈ R) (x) (hx : x ∈ I p) : n.sqrt < p :=
    lt_of_not_ge fun h => (mem_sdiff.mp hp).2 (Nat.mem_primesLE.mpr
      ⟨h,Nat.prime_of_mem_primeFactors (H.factor hB hx)⟩)
  have hd : (R : Set ℕ).PairwiseDisjoint I := by
    intro p hp q hq hne
    refine disjoint_left.mpr fun x hx hx' => hne ?_
    exact unique_large_factor (mem_Icc.mp (H.bound (hB (mem_filter.mp hx).1))).2
      (H.factor hB hx) (H.factor hB hx') (gt p hp x hx) (gt q hq x hx')
  have sub : R.biUnion I ⊆ B := biUnion_subset.mpr fun p _ => filter_subset _ _
  refine le_trans ?_ (card_le_card sub)
  rw [card_biUnion hd, Nat.mul_comm]
  exact card_nsmul_le_sum R (fun p => (I p).card) 2
    (fun p hp => hdeg p (mem_sdiff.mp hp).1)

/-- There are at most π(√n) small vertices, and the huge vertices
contribute at most half the labels. -/
theorem vertex_bound_prime (H : MiddleGraph A n U a b) (hB : B ⊆ A)
    (he : B.card = (vertices a b B).card + u)
    (hdeg : ∀ p ∈ vertices a b B, 2 ≤ (incident a b B {p}).card) :
    (vertices a b B).card ≤ 2 * π n.sqrt + u := by
  have hc : (vertices a b B ∩ Nat.primesLE n.sqrt).card ≤ π n.sqrt :=
    (card_le_card inter_subset_right).trans_eq (Nat.primesLE_card_eq_primeCounting _)
  have := H.huge_count hB hdeg
  have := card_inter_add_card_sdiff (vertices a b B) (Nat.primesLE n.sqrt)
  omega

lemma count_le_cutoff (v : ℕ) : π v ≤ v := by
  have hs : Nat.primesLE v ⊆ Icc 1 v := fun _ h =>
    mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE h).pos,Nat.le_of_mem_primesLE h⟩
  simpa [Nat.primesLE_card_eq_primeCounting,Nat.card_Icc] using card_le_card hs

theorem vertex_bound (H : MiddleGraph A n U a b) (hB : B ⊆ A)
    (he : B.card = (vertices a b B).card + u)
    (hdeg : ∀ p ∈ vertices a b B, 2 ≤ (incident a b B {p}).card) :
    (vertices a b B).card ≤ 2 * n.sqrt + u := by
  have := H.vertex_bound_prime hB he hdeg
  have := count_le_cutoff n.sqrt
  omega

/-- Extract an inclusion-minimal subfamily meeting the prescribed excess. -/
theorem minimal (hex : (vertices a b A).card + u ≤ A.card) :
    ∃ B ⊆ A, B.card = (vertices a b B).card + u ∧
      ∀ T ⊂ B, T.card < (vertices a b T).card + u := by
  obtain ⟨B,hB,hmin⟩ := exists_min_image
    (A.powerset.filter fun T => (vertices a b T).card + u ≤ T.card) card
      ⟨A, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hex⟩⟩
  obtain ⟨hB,hc⟩ := mem_filter.mp hB
  have sub := mem_powerset.mp hB
  have hsmall (T) (ht : T ⊂ B) : T.card < (vertices a b T).card + u := by
    by_contra! h
    exact (card_lt_card ht).not_ge (hmin T
      (mem_filter.mpr ⟨mem_powerset.mpr (ht.1.trans sub), h⟩))
  refine ⟨B,sub,le_antisymm ?_ hc,hsmall⟩
  rcases B.eq_empty_or_nonempty with h | ⟨x,hx⟩
  · rw [h,card_empty]
    exact Nat.zero_le _
  · have := hsmall _ (erase_ssubset hx)
    have := card_le_card (vertices_mono a b (erase_subset x B))
    have := card_erase_add_one hx
    omega

theorem reduce_prime (H : MiddleGraph A n U a b) (hex : (vertices a b A).card + u ≤ A.card) :
    ∃ B ⊆ A, B.card = (vertices a b B).card + u ∧
      (vertices a b B).card ≤ 2 * π n.sqrt + u ∧
      ∀ p ∈ vertices a b B, 2 ≤ (incident a b B {p}).card := by
  obtain ⟨B,hB,he,hmin⟩ := minimal hex
  have hd := degree_two he.ge hmin
  exact ⟨B,hB,he,H.vertex_bound_prime hB he hd,hd⟩

theorem reduce (H : MiddleGraph A n U a b) (hex : (vertices a b A).card + u ≤ A.card) :
    ∃ B ⊆ A, B.card = (vertices a b B).card + u ∧
      (vertices a b B).card ≤ 2 * n.sqrt + u ∧
      ∀ p ∈ vertices a b B, 2 ≤ (incident a b B {p}).card := by
  obtain ⟨B,hB,he,hv,hd⟩ := H.reduce_prime hex
  have := count_le_cutoff n.sqrt
  exact ⟨B,hB,he,by omega,hd⟩

end MiddleGraph
end KiwiLean.P16a
