module

public import KiwiLean.P16a.SupportUpper

/-! Padding a small support witness to a prescribed size. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset
open scoped Nat.Prime

variable {A B P R : Finset ℕ} {r n y : ℕ}

/-- An added prime pays for itself if some integer is missing just that
prime from its support. The integers corresponding to different primes
must be distinct. -/
theorem supported_gain (hR : ∀ p ∈ R, ∃ x ∈ A, x.primeFactors \ P = {p}) :
    (supported A P).card + R.card ≤ (supported A (P ∪ R)).card := by
  have hc : R.card ≤ (supported A (P ∪ R) \ supported A P).card := by
    refine card_le_card_of_surjOn (fun x : ℕ ↦ (x.primeFactors \ P).sup id) ?_
    intro p hp
    obtain ⟨x,hx,he⟩ := hR p hp
    refine ⟨x, mem_sdiff.mpr ⟨mem_supported.mpr ⟨hx, ?_⟩, ?_⟩, ?_⟩
    · intro q hq
      by_cases h : q ∈ P
      · exact mem_union_left _ h
      · have heq : q = p := mem_singleton.mp (he ▸ mem_sdiff.mpr ⟨hq,h⟩)
        exact mem_union_right _ (heq.symm ▸ hp)
    · intro h
      have hh := (mem_supported.mp h).2
      rw [sdiff_eq_empty_iff_subset.mpr hh] at he
      simp at he
    · simp [he]
  have ha := card_sdiff_add_card_eq_card
    (supported_mono (A := A) Subset.rfl (subset_union_left (s₂ := R) (s₁ := P)))
  omega

/-- Preserve positive surplus while increasing the support to an exact size. -/
theorem pad_witness (hP : ∀ p ∈ P, p.Prime) (hs : P.card < (supported A P).card)
    (hR : ∀ p ∈ R, ∃ x ∈ A, x.primeFactors \ P = {p})
    (hr : P.card ≤ r) (ht : r ≤ P.card + R.card) : Witness A r := by
  obtain ⟨T,hT,ht'⟩ := exists_subset_card_eq (show r - P.card ≤ R.card by omega)
  have he (p : ℕ) (hp : p ∈ T) : p.Prime ∧ p ∉ P := by
    obtain ⟨x,_,hx⟩ := hR p (hT hp)
    have hm : p ∈ x.primeFactors \ P := by rw [hx]; exact mem_singleton_self _
    exact ⟨Nat.prime_of_mem_primeFactors (mem_sdiff.mp hm).1, (mem_sdiff.mp hm).2⟩
  have hd : Disjoint P T := disjoint_left.mpr fun p hp h ↦ (he p h).2 hp
  refine ⟨P ∪ T, ?_, ?_, ?_⟩
  · rw [card_union_of_disjoint hd]
    omega
  · intro p hp
    exact (mem_union.mp hp).elim (hP p) (fun h ↦ (he p h).1)
  · have hh := supported_gain (A := A) (P := P) (R := T) (fun p h ↦ hR p (hT h))
    omega

/-- After including the primes up to n/y, every used prime above y that is
still absent has an integer witnessing it. -/
theorem pad_large_primes (hA : A ⊆ Icc 1 n) (hy : 0 < y)
    (hP : ∀ p ∈ P, p.Prime) (hsmall : Nat.primesLE (n/y) ⊆ P)
    (hs : P.card < (supported A P).card) (hr : P.card ≤ r)
    (ht : r ≤ (A.biUnion Nat.primeFactors \ Nat.primesLE y).card) : Witness A r := by
  let H := A.biUnion Nat.primeFactors \ Nat.primesLE y
  have hc : H.card ≤ P.card + (H \ P).card := by
    have hu : H ⊆ P ∪ H \ P := by
      intro p hp
      by_cases h : p ∈ P
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hp,h⟩)
    exact (card_le_card hu).trans (card_union_le _ _)
  refine pad_witness hP hs (R := H \ P) ?_ hr (ht.trans hc)
  intro p hp
  obtain ⟨hpH,hpP⟩ := mem_sdiff.mp hp
  obtain ⟨hpA,hpy⟩ := mem_sdiff.mp hpH
  obtain ⟨x,hx,hpx⟩ := mem_biUnion.mp hpA
  have hlarge : y < p := lt_of_not_ge fun h ↦ hpy (Nat.mem_primesLE.mpr
    ⟨h,Nat.prime_of_mem_primeFactors hpx⟩)
  refine ⟨x,hx,Subset.antisymm ?_ (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hpx,hpP⟩))⟩
  intro q hq
  obtain ⟨hqx,hqP⟩ := mem_sdiff.mp hq
  refine mem_singleton.mpr (by_contra fun hne ↦ ?_)
  have hm := factors_mul_le (mem_Icc.mp (hA hx)).2 hqx hpx hne
  have hq' := (Nat.le_div_iff_mul_le hy).mpr ((Nat.mul_le_mul_left q hlarge.le).trans hm)
  exact hqP (hsmall (Nat.mem_primesLE.mpr ⟨hq',Nat.prime_of_mem_primeFactors hqx⟩))

/-- The subfamily version used in the improved exponent range. Paying for
all the small primes from the surplus leaves room to add large primes. -/
theorem pad_subfamily (hA : A ⊆ Icc 1 n) (hy : 0 < y) (hB : B ⊆ A)
    (hs : (B.biUnion Nat.primeFactors).card + π (n/y) < B.card) (hr : B.card ≤ r)
    (ht : r ≤ (A.biUnion Nat.primeFactors \ Nat.primesLE y).card) : Witness A r := by
  let P := B.biUnion Nat.primeFactors ∪ Nat.primesLE (n/y)
  have hc : P.card < B.card := by
    apply lt_of_le_of_lt (card_union_le _ _)
    rwa [Nat.primesLE_card_eq_primeCounting]
  have hsub : B ⊆ supported A P := by
    intro x hx
    exact mem_supported.mpr ⟨hB hx, fun _ hp ↦ mem_union_left _ (mem_biUnion.mpr ⟨x,hx,hp⟩)⟩
  refine pad_large_primes hA hy ?_ subset_union_right (hc.trans_le (card_le_card hsub))
    (hc.le.trans hr) ht
  intro p hp
  rcases mem_union.mp hp with h | h
  · obtain ⟨_,_,h'⟩ := mem_biUnion.mp h
    exact Nat.prime_of_mem_primeFactors h'
  · exact Nat.prime_of_mem_primesLE h

end KiwiLean.P16a
