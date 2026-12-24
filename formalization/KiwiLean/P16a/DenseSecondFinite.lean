module

public import KiwiLean.P16a.Pool
public import KiwiLean.P16a.PrimesGrowth

/-! Pair each of a collection of distinct primes with each of two disjoint
cofactor supports. A positive-excess family must use both supports. -/
@[expose] public section
namespace KiwiLean.P16a.Second
open Finset Filter Real
open scoped Nat.Prime

private def side (A P : Finset ℕ) := P.image (fun p => p * ∏ q ∈ A, q)

variable {A B P S : Finset ℕ} {n t b : ℕ}

private lemma side_card (ha : ∀ p ∈ A, p.Prime) (P : Finset ℕ) :
    (side A P).card = P.card := by
  have hp : 0 < ∏ q ∈ A, q := prod_pos fun q h => (ha q h).pos
  exact card_image_of_injective _ fun _ _ he => Nat.eq_of_mul_eq_mul_right hp he

private lemma recover (ha : ∀ p ∈ A, p.Prime) {p : ℕ} (hp : p.Prime) :
    (p * ∏ q ∈ A, q).primeFactors = insert p A := by
  have h : 0 < ∏ q ∈ A, q := prod_pos fun q h => (ha q h).pos
  rw [Nat.primeFactors_mul hp.ne_zero h.ne',hp.primeFactors,primeFactors_pool_prod ha,
    singleton_union]

private lemma side_spec (ha : ∀ p ∈ A, p.Prime) (hp : ∀ p ∈ P, p.Prime)
    {x : ℕ} (hx : x ∈ side A P) : ∃ p ∈ P, x.primeFactors = insert p A := by
  obtain ⟨p,h,rfl⟩ := mem_image.mp hx
  exact ⟨p,h,recover ha (hp p h)⟩

private lemma side_support (ha : ∀ p ∈ A, p.Prime) (hp : ∀ p ∈ P, p.Prime)
    {x : ℕ} (hx : x ∈ side A P) (hs : x.primeFactors ⊆ S) :
    A ⊆ S ∧ x ∈ side A (P ∩ S) := by
  obtain ⟨p,h,rfl⟩ := mem_image.mp hx
  rw [recover ha (hp p h),insert_subset_iff] at hs
  exact ⟨hs.2,mem_image.mpr ⟨p,mem_inter.mpr ⟨h,hs.1⟩,rfl⟩⟩

private lemma small (ha : ∀ p ∈ A, p.Prime) (hb : ∀ p ∈ B, p.Prime)
    (hp : ∀ p ∈ P, p.Prime) (hd : Disjoint (A ∪ B) P) (hc : (A ∪ B).card = 2*b)
    (hs : S.card ≤ 4*b) : (supported (side A P ∪ side B P) S).card ≤ S.card := by
  let T := P ∩ S
  by_cases hua : A ⊆ S
  · by_cases hub : B ⊆ S
    · have hsub : supported (side A P ∪ side B P) S ⊆ side A T ∪ side B T := by
        intro x hx
        obtain ⟨hx,hf⟩ := mem_supported.mp hx
        rcases mem_union.mp hx with hx | hx
        · exact mem_union_left _ (side_support ha hp hx hf).2
        · exact mem_union_right _ (side_support hb hp hx hf).2
      have hh := (card_le_card hsub).trans (card_union_le _ _)
      rw [side_card ha,side_card hb] at hh
      have hh' := card_le_card (union_subset (union_subset hua hub) (inter_subset_right (s₁ := P)))
      rw [card_union_of_disjoint (hd.mono_right inter_subset_left),hc] at hh'
      unfold T at hh
      omega
    · have hsub : supported (side A P ∪ side B P) S ⊆ side A T := by
        intro x hx
        obtain ⟨hx,hf⟩ := mem_supported.mp hx
        rcases mem_union.mp hx with hx | hx
        · exact (side_support ha hp hx hf).2
        · exact (hub (side_support hb hp hx hf).1).elim
      exact (card_le_card hsub).trans ((side_card ha T).trans_le (card_le_card inter_subset_right))
  · have hsub : supported (side A P ∪ side B P) S ⊆ side B T := by
      intro x hx
      obtain ⟨hx,hf⟩ := mem_supported.mp hx
      rcases mem_union.mp hx with hx | hx
      · exact (hua (side_support ha hp hx hf).1).elim
      · exact (side_support hb hp hx hf).2
    exact (card_le_card hsub).trans ((side_card hb T).trans_le (card_le_card inter_subset_right))

private lemma side_range {X Y : ℕ} (hA : A ⊆ Nat.primesLE X) (hP : P ⊆ Nat.primesLE Y)
    (hc : A.card = b) (h : Y * X^b ≤ n) : side A P ⊆ Icc 1 n := by
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  have ha (q : ℕ) (hq : q ∈ A) := Nat.mem_primesLE.mp (hA hq)
  obtain ⟨hp',hp⟩ := Nat.mem_primesLE.mp (hP hp)
  refine mem_Icc.mpr ⟨Nat.mul_pos hp.pos (prod_pos fun q hq => (ha q hq).2.pos), ?_⟩
  rw [← hc] at h
  exact (Nat.mul_le_mul hp' (A.prod_le_pow_card (fun q => q) X fun q hq => (ha q hq).1)).trans h

theorem finite_lower {X Y : ℕ} (ht : 0 < t) (hb : 0 < b) (hx : X ≤ n) (hy : Y ≤ n)
    (hsmall : 2*b ≤ π X) (hbig : t + 4*b ≤ π Y) (h : Y * X^b ≤ n) :
    4*b+1 ≤ f (π n+t) n := by
  obtain ⟨A,hA,hcA⟩ := exists_prime_pool (show b ≤ π X by omega)
  rw [← Nat.primesLE_card_eq_primeCounting] at hsmall hbig
  obtain ⟨B,hB',hcB⟩ := exists_subset_card_eq
    (le_trans (show b ≤ (Nat.primesLE X).card - A.card by omega)
      (le_card_sdiff (s := A) (t := Nat.primesLE X)))
  have hB := hB'.trans sdiff_subset
  have hd : Disjoint A B := disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp (hB' h₂)).2 h₁
  have hc : (A ∪ B).card = 2*b := by rw [card_union_of_disjoint hd]; omega
  obtain ⟨P,hP',hcP⟩ := exists_subset_card_eq
    (le_trans (show t+2*b ≤ (Nat.primesLE Y).card - (A ∪ B).card by omega)
      (le_card_sdiff (s := A ∪ B) (t := Nat.primesLE Y)))
  have hP := hP'.trans sdiff_subset
  have hd' : Disjoint (A ∪ B) P :=
    disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp (hP' h₂)).2 h₁
  have ha (p) (hp : p ∈ A) := Nat.prime_of_mem_primesLE (hA hp)
  have hb' (p) (hp : p ∈ B) := Nat.prime_of_mem_primesLE (hB hp)
  have hp (p) (hh : p ∈ P) := Nat.prime_of_mem_primesLE (hP hh)
  have he : Disjoint (side A P) (side B P) := by
    refine disjoint_left.mpr fun x hx₁ hx₂ => ?_
    obtain ⟨p,_,he₁⟩ := side_spec ha hp hx₁
    obtain ⟨q,hq,he₂⟩ := side_spec hb' hp hx₂
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
    have hh : a ∈ insert q B := by rw [← he₂,he₁]; exact mem_insert_of_mem ha
    rcases mem_insert.mp hh with rfl | hh
    · exact disjoint_left.mp hd' (mem_union_left _ ha) hq
    · exact disjoint_left.mp hd ha hh
  have hpool : (A ∪ B) ∪ P ⊆ Nat.primesLE n :=
    union_subset ((union_subset hA hB).trans (Nat.primesLE_mono hx)) (hP.trans (Nat.primesLE_mono hy))
  refine f_lower_pool hpool
    (union_subset (side_range hA hP hcA h) (side_range hB hP hcB h)) ?_ ?_ ht ?_
  · intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨p,hh,hh'⟩ := side_spec ha hp hx
      rw [hh']
      exact insert_subset (mem_union_right _ hh) (subset_union_left.trans subset_union_left)
    · obtain ⟨p,hh,hh'⟩ := side_spec hb' hp hx
      rw [hh']
      exact insert_subset (mem_union_right _ hh) (subset_union_right.trans subset_union_left)
  · rw [card_union_of_disjoint he,card_union_of_disjoint hd',side_card ha,side_card hb']
    omega
  · exact fun _ _ hs => small ha hb' hp hd' hc hs

end KiwiLean.P16a.Second
