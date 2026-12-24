module

public import KiwiLean.P16a.Support

/-! Classical Erdős–Straus bound with the number of primes fixed in advance. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset
open scoped Nat.Prime

variable {A P T : Finset ℕ} {k n x p q : ℕ}

lemma factors_mul_le (hx : x ≤ n) (hp : p ∈ x.primeFactors)
    (hq : q ∈ x.primeFactors) (hne : p ≠ q) : p * q ≤ n := by
  obtain ⟨hp',hpv,hx'⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hq',hqv,_⟩ := Nat.mem_primeFactors.mp hq
  have hd := ((Nat.coprime_primes hp' hq').mpr hne).mul_dvd_of_dvd_of_dvd hpv hqv
  exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hx') hd).trans hx

/-- Two distinct primes above the square root cannot occur together. -/
lemma unique_large_factor (hx : x ≤ n) (hp : p ∈ x.primeFactors)
    (hq : q ∈ x.primeFactors) (hp' : n.sqrt < p) (hq' : n.sqrt < q) : p = q := by
  by_contra hne
  exact (Nat.lt_succ_sqrt n).not_ge ((Nat.mul_le_mul hp' hq').trans (factors_mul_le hx hp hq hne))

private def incident (A : Finset ℕ) (p : ℕ) := A.filter fun x ↦ p ∈ x.primeFactors

private def large (n : ℕ) := Nat.primesLE n \ Nat.primesLE n.sqrt

private lemma large_gt (hp : p ∈ large n) : n.sqrt < p := by
  obtain ⟨h,h'⟩ := mem_sdiff.mp hp
  exact lt_of_not_ge fun hle ↦ h' (Nat.mem_primesLE.mpr ⟨hle, Nat.prime_of_mem_primesLE h⟩)

/-- The integers incident to selected large primes give disjoint contributions. -/
private lemma repeated_bound (hA : A ⊆ Icc 1 n) (hT : T ⊆ large n)
    (hr : ∀ p ∈ T, 2 ≤ (incident A p).card) :
    T.card * 2 ≤ (supported A (Nat.primesLE n.sqrt ∪ T)).card := by
  have hd : (T : Set ℕ).PairwiseDisjoint (incident A) := by
    intro p hp q hq hne
    refine disjoint_left.mpr fun x hx hy ↦ ?_
    obtain ⟨hax,hpx⟩ := mem_filter.mp hx
    exact hne (unique_large_factor (mem_Icc.mp (hA hax)).2 hpx (mem_filter.mp hy).2
      (large_gt (hT hp)) (large_gt (hT hq)))
  have hs : T.biUnion (incident A) ⊆ supported A (Nat.primesLE n.sqrt ∪ T) := by
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
    obtain ⟨hax,hpx⟩ := mem_filter.mp hx
    refine mem_supported.mpr ⟨hax, ?_⟩
    intro q hq
    by_cases h : q ≤ n.sqrt
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨h,Nat.prime_of_mem_primeFactors hq⟩)
    · have he := unique_large_factor (mem_Icc.mp (hA hax)).2 hpx hq
        (large_gt (hT hp)) (lt_of_not_ge h)
      exact mem_union_right _ (he ▸ hp)
  refine le_trans ?_ (card_le_card hs)
  rw [card_biUnion hd]
  exact card_nsmul_le_sum T (fun p ↦ (incident A p).card) 2 hr

/-- If every omitted prime occurs at most once, the cost in lost integers
is at most the number of omitted primes. -/
lemma omitted_bound (hA : A ⊆ Icc 1 n) (hP : P ⊆ Nat.primesLE n)
    (ho : ∀ p ∈ Nat.primesLE n \ P, (A.filter fun x ↦ p ∈ x.primeFactors).card ≤ 1) :
    A.card + P.card ≤ (supported A P).card + π n := by
  have hs : A \ supported A P ⊆ (Nat.primesLE n \ P).biUnion (incident A) := by
    intro x hx
    obtain ⟨hxa,hxs⟩ := mem_sdiff.mp hx
    have hne : ¬ x.primeFactors ⊆ P := fun h ↦ hxs (mem_supported.mpr ⟨hxa,h⟩)
    obtain ⟨p,hp,hp'⟩ := not_subset.mp hne
    exact mem_biUnion.mpr ⟨p, mem_sdiff.mpr ⟨primeFactors_subset hA hxa hp,hp'⟩,
      mem_filter.mpr ⟨hxa,hp⟩⟩
  have hc := (card_le_card hs).trans (card_biUnion_le.trans
    (sum_le_card_nsmul _ (fun p ↦ (incident A p).card) 1 ho))
  rw [smul_eq_mul, mul_one] at hc
  have h₁ := card_sdiff_add_card_eq_card (show supported A P ⊆ A from filter_subset _ _)
  have h₂ := card_sdiff_add_card_eq_card hP
  rw [Nat.primesLE_card_eq_primeCounting] at h₂
  omega

/-- Whenever 2π(√n)+1 ≤ π(n), the classical number of primes itself works.
The selected primes consist of the small primes and π(√n)+1 large primes,
giving priority to the ones occurring more than once. -/
theorem forces_classical (hk : π n < k) (hn : 2 * π n.sqrt + 1 ≤ π n) :
    Forces k n (2 * π n.sqrt + 1) := by
  intro A hA ha
  let R := (large n).filter fun p ↦ 2 ≤ (incident A p).card
  have hr : R ⊆ large n := filter_subset _ _
  have hs : Nat.primesLE n.sqrt ⊆ Nat.primesLE n := Nat.primesLE_mono (Nat.sqrt_le_self n)
  have hsize : π n.sqrt + 1 ≤ (large n).card := by
    unfold large
    rw [card_sdiff_of_subset hs, Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_card_eq_primeCounting]
    omega
  obtain ⟨T,hT,ht,hchoice⟩ : ∃ T ⊆ large n, T.card = π n.sqrt + 1 ∧ (T ⊆ R ∨ R ⊆ T) := by
    rcases le_total (π n.sqrt + 1) R.card with hh | hh
    · obtain ⟨T,hT,ht⟩ := exists_subset_card_eq hh
      exact ⟨T,hT.trans hr,ht,Or.inl hT⟩
    · obtain ⟨T,hRT,hT,ht⟩ := exists_subsuperset_card_eq hr hh hsize
      exact ⟨T,hT,ht,Or.inr hRT⟩
  let P := Nat.primesLE n.sqrt ∪ T
  have hP : P ⊆ Nat.primesLE n := union_subset hs (hT.trans sdiff_subset)
  have hp : P.card = 2 * π n.sqrt + 1 := by
    unfold P
    rw [card_union_of_disjoint (disjoint_sdiff.mono_right hT),
      Nat.primesLE_card_eq_primeCounting, ht]
    omega
  refine ⟨P,hp, fun _ h ↦ Nat.prime_of_mem_primesLE (hP h), ?_⟩
  rcases hchoice with h | h
  · have hh : T.card * 2 ≤ (supported A P).card :=
      repeated_bound hA hT fun _ hu ↦ (mem_filter.mp (h hu)).2
    omega
  · have ho : ∀ p ∈ Nat.primesLE n \ P, (incident A p).card ≤ 1 := by
      intro p hp'
      obtain ⟨hp₁,hp₂⟩ := mem_sdiff.mp hp'
      by_contra! hne
      have hp₃ : p ∈ large n := mem_sdiff.mpr ⟨hp₁, fun hm ↦ hp₂ (mem_union_left _ hm)⟩
      exact hp₂ (mem_union_right _ (h (mem_filter.mpr ⟨hp₃,hne⟩)))
    have hh := omitted_bound hA hP ho
    omega

/-- A common exact witness size for all n, including the small cases in
which the classical upper bound exceeds the number of primes available. -/
theorem forces_classical_min (hk : π n < k) :
    Forces k n (min (2 * π n.sqrt + 1) (π n)) := by
  rcases le_total (2 * π n.sqrt + 1) (π n) with h | h
  · rw [min_eq_left h]
    exact forces_classical hk h
  · rw [min_eq_right h]
    exact forces_primeCounting hk

/-- The Erdős–Straus upper bound in the first exponent regime. -/
theorem f_le_classical (hk : π n < k) : f k n ≤ 2 * π n.sqrt + 1 :=
  (f_le (forces_classical_min hk)).trans (min_le_left _ _)

/-- If the family is large enough, the classical number of primes can be
used literally even when there are fewer than that many primes up to n. -/
theorem forces_classical_exact (hk : π n < k) (hk' : 2 * π n.sqrt + 1 < k) :
    Forces k n (2 * π n.sqrt + 1) := by
  rcases le_total (2 * π n.sqrt + 1) (π n) with h | h
  · exact forces_classical hk h
  intro A hA ha
  obtain ⟨P,hP,hc,hpr⟩ := pad_primes (P := Nat.primesLE n)
    (fun _ hp ↦ Nat.prime_of_mem_primesLE hp)
    ((Nat.primesLE_card_eq_primeCounting n).le.trans h)
  have hs : A ⊆ supported A P :=
    fun _ hx ↦ mem_supported.mpr ⟨hx, (primeFactors_subset hA hx).trans hP⟩
  exact ⟨P,hc,hpr,(hk'.trans_eq ha.symm).trans_le (card_le_card hs)⟩

/-- A direct polynomial form of the first-regime upper estimate. -/
theorem f_sq_le (hk : π n < k) : f k n ^ 2 ≤ 4 * n := by
  have hh (m : ℕ) : π m ≤ m-1 := by
    have hs : Nat.primesLE m ⊆ Icc 2 m :=
      fun _ hp ↦ mem_Icc.mpr ⟨Nat.two_le_of_mem_primesLE hp, Nat.le_of_mem_primesLE hp⟩
    have hc := card_le_card hs
    rw [Nat.primesLE_card_eq_primeCounting, Nat.card_Icc] at hc
    omega
  have h : f k n ≤ 2 * n.sqrt := by
    by_cases hn : n = 0
    · have h₁ := f_le_primeCounting hk
      have := hh n
      omega
    · have h₁ : 1 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
      have := hh n.sqrt
      have := f_le_classical hk
      omega
  have h' := Nat.pow_le_pow_left h 2
  rw [mul_pow, sq n.sqrt] at h'
  exact h'.trans (Nat.mul_le_mul_left 4 (Nat.sqrt_le n))

end KiwiLean.P16a
