module

public import KiwiLean.P16a.Support

/-!
The uniform-subset lower construction for the Erdős–Straus problem. First
pass from a family supported in a pool to the full interval by adjoining
the primes outside the pool. Then realize distinct subsets as products.
-/
@[expose] public section
namespace KiwiLean.P16a
open Finset
open scoped Nat.Prime

variable {P X : Finset ℕ} {m n t L U N r : ℕ}

/-- A pool of exactly N primes, each at most U. -/
theorem exists_prime_pool (hN : N ≤ π U) :
    ∃ P ⊆ Nat.primesLE U, P.card = N :=
  exists_subset_card_eq (hN.trans_eq (Nat.primesLE_card_eq_primeCounting U).symm)

/-- Adding every prime outside P cannot produce excess on a small support:
each new number charges a distinct prime outside P. -/
theorem f_lower_pool (hP : P ⊆ Nat.primesLE n) (hX : X ⊆ Icc 1 n)
    (hs : ∀ x ∈ X, x.primeFactors ⊆ P) (hc : X.card = P.card + t) (ht : 0 < t)
    (hsmall : ∀ S ⊆ P, S.card ≤ L → (supported X S).card ≤ S.card) :
    L + 1 ≤ f (π n + t) n := by
  let Q := Nat.primesLE n \ P
  have hd : Disjoint X Q := by
    refine disjoint_left.mpr fun x hx hq ↦ ?_
    obtain ⟨hp,hp'⟩ := mem_sdiff.mp hq
    have hm : x ∈ x.primeFactors := by
      rw [(Nat.prime_of_mem_primesLE hp).primeFactors]
      exact mem_singleton_self _
    exact hp' (hs x hx hm)
  have hcard : (X ∪ Q).card = π n + t := by
    have h : Q.card + P.card = π n :=
      (card_sdiff_add_card_eq_card hP).trans (Nat.primesLE_card_eq_primeCounting n)
    rw [card_union_of_disjoint hd]
    omega
  have hn : X ∪ Q ⊆ Icc 1 n := by
    refine union_subset hX fun q hq ↦ ?_
    obtain ⟨hqn,hpr⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hq).1
    exact mem_Icc.mpr ⟨hpr.pos,hqn⟩
  by_contra! h
  obtain ⟨S,hS,_,hh⟩ := f_spec (show π n < π n + t by omega) (X ∪ Q) hn hcard
  have hl : (S ∩ P).card ≤ L :=
    (card_le_card inter_subset_left).trans (by omega)
  have h₁ := hsmall (S ∩ P) inter_subset_right hl
  have h₂ : supported (X ∪ Q) S ⊆ supported X (S ∩ P) ∪ S \ P := by
    intro x hx
    obtain ⟨hx,hw⟩ := mem_supported.mp hx
    rcases mem_union.mp hx with hx | hx
    · exact mem_union_left _ (mem_supported.mpr ⟨hx,subset_inter hw (hs x hx)⟩)
    · obtain ⟨hp,hp'⟩ := mem_sdiff.mp hx
      rw [(Nat.prime_of_mem_primesLE hp).primeFactors] at hw
      exact mem_union_right _ (mem_sdiff.mpr ⟨singleton_subset_iff.mp hw,hp'⟩)
  have h₃ := (card_le_card h₂).trans (card_union_le _ _)
  have h₄ := card_inter_add_card_sdiff S P
  omega

/-- A squarefree product recovers the chosen set of primes. -/
theorem primeFactors_pool_prod (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, p).primeFactors = P := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hp' := hP p (mem_insert_self _ _)
    have h₁ : ∀ q ∈ P, q.Prime := fun q hq ↦ hP q (mem_insert_of_mem hq)
    have h₂ : 0 < ∏ q ∈ P, q := prod_pos fun q hq ↦ (h₁ q hq).pos
    rw [prod_insert hp, Nat.primeFactors_mul hp'.ne_zero h₂.ne', hp'.primeFactors, ih h₁]
    simp

/-- Realize a labelled family of distinct sets by their products. -/
theorem f_lower_products (hP : P ⊆ Nat.primesLE n) (A : Fin m → Finset ℕ)
    (ha : ∀ i, A i ⊆ P) (hi : Function.Injective A)
    (hprod : ∀ i, (∏ p ∈ A i, p) ≤ n)
    (hsmall : ∀ S ⊆ P, S.card ≤ L →
      (univ.filter fun i ↦ A i ⊆ S).card ≤ S.card)
    (hm : m = P.card + t) (ht : 0 < t) :
    L + 1 ≤ f (π n + t) n := by
  let g (i : Fin m) := ∏ p ∈ A i, p
  have hp (i : Fin m) (p : ℕ) (h : p ∈ A i) : p.Prime := Nat.prime_of_mem_primesLE (hP (ha i h))
  have hg (i : Fin m) : (g i).primeFactors = A i := primeFactors_pool_prod (hp i)
  have hinj : Function.Injective g := fun i j he ↦ hi (by rw [← hg i, ← hg j, he])
  refine f_lower_pool (X := univ.image g) hP ?_ ?_ ?_ ht ?_
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨prod_pos (fun p h ↦ (hp i p h).pos), hprod i⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [hg]
    exact ha i
  · rw [card_image_iff.mpr hinj.injOn, card_univ, Fintype.card_fin, hm]
  · intro S hS hL
    unfold supported
    rw [filter_image]
    simp_rw [hg]
    exact card_image_le.trans (hsmall S hS hL)

/-- Uniform r-subsets of a pool of primes up to U give a lower bound
whenever U^r ≤ n. This includes the construction for every arity r ≥ 3. -/
theorem f_lower_uniform (hP : P ⊆ Nat.primesLE U) (A : Fin m → Finset ℕ)
    (ha : ∀ i, A i ⊆ P) (hc : ∀ i, (A i).card = r) (hi : Function.Injective A)
    (hsmall : ∀ S ⊆ P, S.card ≤ L →
      (univ.filter fun i ↦ A i ⊆ S).card ≤ S.card)
    (hm : m = P.card + t) (hn : U^r ≤ n) (hr : 3 ≤ r) (ht : 0 < t) :
    L + 1 ≤ f (π n + t) n := by
  have hu : U ≤ n := (Nat.le_pow (show 0 < r by omega)).trans hn
  refine f_lower_products (hP.trans (Nat.primesLE_mono hu)) A ha hi ?_ hsmall hm ht
  intro i
  have h : (∏ p ∈ A i, p) ≤ ∏ _p ∈ A i, U :=
    prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun _ hp ↦ Nat.le_of_mem_primesLE (hP (ha i hp))
  rw [prod_const, hc] at h
  exact h.trans hn

end KiwiLean.P16a
