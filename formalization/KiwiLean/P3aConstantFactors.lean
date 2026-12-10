module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Simultaneous decomposition of the prescribed valuations in P3a

Each occurrence in the prime factor list of the base is one independently
chosen digit slot, including multiple occurrences of the same prime. Base
prime valuations prescribe the sum of the slot exponents. Off-base valuations
supply two positive multipliers supported away from the base.
-/

@[expose] public section

namespace KiwiLean.P3a

open Finset

/-- The `a`-fold sumset of the allowed exponents, with ordered witnesses. -/
def FoldSumset (E : ℕ → Prop) (a v : ℕ) : Prop :=
  ∃ f : Fin a → ℕ, (∀ i, E (f i)) ∧ ∑ i, f i = v

/-- A prime slot is an occurrence in the prime factor list of the base. -/
def primeSlot (b : ℕ) (i : Fin b.primeFactorsList.length) : ℕ :=
  b.primeFactorsList.get i

theorem primeSlot_mem {b : ℕ} (i : Fin b.primeFactorsList.length) :
    primeSlot b i ∈ b.primeFactors :=
  Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr (List.get_mem _ i)

theorem primeSlot_prime {b : ℕ} (i : Fin b.primeFactorsList.length) :
    (primeSlot b i).Prime :=
  Nat.prime_of_mem_primeFactors (primeSlot_mem i)

theorem prod_primeSlot {b : ℕ} (hb : b ≠ 0) : ∏ i, primeSlot b i = b :=
  (Fin.prod_univ_getElem b.primeFactorsList).trans (Nat.prod_primeFactorsList hb)

private theorem primeSlot_card (b p : ℕ) :
    Fintype.card {i : Fin b.primeFactorsList.length // primeSlot b i = p} =
      b.factorization p := by
  rw [Fintype.card_subtype]
  let v : List.Vector ℕ b.primeFactorsList.length := ⟨b.primeFactorsList, rfl⟩
  exact (Fin.card_filter_univ_eq_vector_get_eq_count p v).trans Nat.primeFactorsList_count_eq

private noncomputable def primeSlotEquiv (b p : ℕ) :
    {i : Fin b.primeFactorsList.length // primeSlot b i = p} ≃ Fin (b.factorization p) :=
  (Fintype.equivFin _).trans (finCongr (primeSlot_card b p))

private theorem exists_primeSlot_exponents {b c : ℕ} {E : ℕ → Prop}
    (hbase : ∀ p, p.Prime → p ∣ b → FoldSumset E (b.factorization p) (c.factorization p)) :
    ∃ e : Fin b.primeFactorsList.length → ℕ, (∀ i, E (e i)) ∧
      ∀ p ∈ b.primeFactors, ∑ i ∈ univ.filter (fun i => primeSlot b i = p), e i =
        c.factorization p := by
  classical
  have he (p : b.primeFactors) :
      FoldSumset E (b.factorization p.val) (c.factorization p.val) :=
    hbase p.val (Nat.prime_of_mem_primeFactors p.property) (Nat.dvd_of_mem_primeFactors p.property)
  simp only [FoldSumset] at he
  choose f hf hsum using he
  let e (i : Fin b.primeFactorsList.length) : ℕ :=
    f ⟨primeSlot b i, primeSlot_mem i⟩ (primeSlotEquiv b (primeSlot b i) ⟨i, rfl⟩)
  refine ⟨e, fun i => hf _ _, fun p hp => ?_⟩
  calc
    _ = ∑ i : {i : Fin b.primeFactorsList.length // primeSlot b i = p}, e i.val := by
      exact Finset.sum_subtype _ (fun i => by simp) e
    _ = ∑ j : Fin (b.factorization p), f ⟨p, hp⟩ j := by
      apply Fintype.sum_equiv (primeSlotEquiv b p)
      rintro ⟨i, hi⟩
      subst p
      rfl
    _ = _ := hsum ⟨p, hp⟩

private theorem factorization_prod_primeSlot (b : ℕ) (e : Fin b.primeFactorsList.length → ℕ)
    (p : ℕ) :
    (∏ i, primeSlot b i ^ e i).factorization p =
      ∑ i ∈ univ.filter (fun i => primeSlot b i = p), e i := by
  rw [Nat.factorization_prod_apply (fun i _ => pow_ne_zero _ (primeSlot_prime i).ne_zero),
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [(primeSlot_prime i).factorization_pow, Finsupp.single_apply]

/-- Decompose the constant into the base-prime slot factors and the two
off-base multipliers. Each slot's exponent is chosen independently from `E`. -/
theorem exists_constantFactors {b c d : ℕ} {E : ℕ → Prop}
    (hb : b ≠ 0) (hc : c ≠ 0)
    (hbase : ∀ p, p.Prime → p ∣ b → FoldSumset E (b.factorization p) (c.factorization p))
    (houtside : ∀ p, p.Prime → ¬ p ∣ b →
      ∃ u v : ℕ, c.factorization p = d * u + (d - 1) * v) :
    ∃ (e : Fin b.primeFactorsList.length → ℕ) (m Q : ℕ),
      (∀ i, E (e i)) ∧ 0 < m ∧ 0 < Q ∧ m.Coprime b ∧ Q.Coprime b ∧
        c = (∏ i, primeSlot b i ^ e i) * m ^ d * Q ^ (d - 1) := by
  classical
  obtain ⟨e, he, hesum⟩ := exists_primeSlot_exponents hbase
  let outside := c.primeFactors \ b.primeFactors
  have hmult (p : ℕ) : ∃ u v : ℕ,
      (p ∈ outside → c.factorization p = d * u + (d - 1) * v) ∧
        (p ∉ outside → u = 0 ∧ v = 0) := by
    by_cases hp : p ∈ outside
    · obtain ⟨hpc, hpb⟩ := Finset.mem_sdiff.mp hp
      have hprime := Nat.prime_of_mem_primeFactors hpc
      obtain ⟨u, v, hv⟩ := houtside p hprime (fun hpb' => hpb (hprime.mem_primeFactors hpb' hb))
      exact ⟨u, v, fun _ => hv, fun h => (h hp).elim⟩
    · exact ⟨0, 0, fun h => (hp h).elim, fun _ => ⟨rfl, rfl⟩⟩
  choose u v huv using hmult
  have huf (p : ℕ) (hp : u p ≠ 0) : p ∈ outside := by
    by_contra hn
    exact hp ((huv p).2 hn).1
  have hvf (p : ℕ) (hp : v p ≠ 0) : p ∈ outside := by
    by_contra hn
    exact hp ((huv p).2 hn).2
  let U : ℕ →₀ ℕ := Finsupp.onFinset outside u huf
  let V : ℕ →₀ ℕ := Finsupp.onFinset outside v hvf
  have hUs : U.support ⊆ outside := fun p hp => huf p (Finsupp.mem_support_iff.mp hp)
  have hVs : V.support ⊆ outside := fun p hp => hvf p (Finsupp.mem_support_iff.mp hp)
  have hpout {p : ℕ} (hp : p ∈ outside) : p.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
  let m := U.prod (· ^ ·)
  let Q := V.prod (· ^ ·)
  have hm : 0 < m := Finset.prod_pos fun p hp => pow_pos (hpout (hUs hp)).pos _
  have hQ : 0 < Q := Finset.prod_pos fun p hp => pow_pos (hpout (hVs hp)).pos _
  have hmval : m.factorization = U := Nat.factorization_prod_pow_eq_self fun _ hp => hpout (hUs hp)
  have hQval : Q.factorization = V := Nat.factorization_prod_pow_eq_self fun _ hp => hpout (hVs hp)
  have offBase {n : ℕ} {F : ℕ →₀ ℕ} (hn : n ≠ 0) (hnval : n.factorization = F)
      (hF : F.support ⊆ outside) : n.Coprime b := by
    apply (Nat.disjoint_primeFactors hn hb).mp
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    have hFp : p ∈ F.support := by simpa only [← hnval, Nat.support_factorization] using hp
    exact (Finset.mem_sdiff.mp (hF hFp)).2 hp'
  let P := ∏ i, primeSlot b i ^ e i
  have hP : 0 < P := Finset.prod_pos fun i _ => pow_pos (primeSlot_prime i).pos _
  refine ⟨e, m, Q, he, hm, hQ, offBase hm.ne' hmval hUs, offBase hQ.ne' hQval hVs, ?_⟩
  change c = P * m ^ d * Q ^ (d - 1)
  apply Nat.eq_of_factorization_eq hc (mul_ne_zero
    (mul_ne_zero hP.ne' (pow_ne_zero _ hm.ne')) (pow_ne_zero _ hQ.ne'))
  intro p
  rw [Nat.factorization_mul (mul_ne_zero hP.ne' (pow_ne_zero _ hm.ne')) (pow_ne_zero _ hQ.ne'),
    Nat.factorization_mul hP.ne' (pow_ne_zero _ hm.ne')]
  simp only [Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul,
    hmval, hQval, U, V, Finsupp.onFinset_apply, P, factorization_prod_primeSlot]
  by_cases hpb : p ∈ b.primeFactors
  · have hpo : p ∉ outside := fun h => (Finset.mem_sdiff.mp h).2 hpb
    obtain ⟨hu, hv⟩ := (huv p).2 hpo
    simp [hesum p hpb, hu, hv]
  have hsum : ∑ i ∈ univ.filter (fun i => primeSlot b i = p), e i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hq := (Finset.mem_filter.mp hi).2
    exact (hpb (hq ▸ primeSlot_mem i)).elim
  rw [hsum, zero_add]
  by_cases hpo : p ∈ outside
  · exact (huv p).1 hpo
  have hpc : p ∉ c.primeFactors := fun hp => hpo (Finset.mem_sdiff.mpr ⟨hp, hpb⟩)
  have hc0 : c.factorization p = 0 :=
    Finsupp.notMem_support_iff.mp hpc
  obtain ⟨hu, hv⟩ := (huv p).2 hpo
  simp [hc0, hu, hv]

#print axioms exists_constantFactors

end KiwiLean.P3a
