import EulerPrimeSupport
import Mathlib.Data.Nat.Factorization.Basic
namespace KiwiLean.P3a
open ArithmeticFunction
open scoped BigOperators

noncomputable def valuationProduct (S : Finset ℕ) (v : S → ℕ) : ℕ :=
  ∏ p : S, p.val ^ v p

def valuationVector (S : Finset ℕ) (n : ℕ) : S → ℕ :=
  fun p => n.factorization p.val

theorem valuationProduct_pos (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (v : S → ℕ) :
    0 < valuationProduct S v :=
  Finset.prod_pos fun p _ => pow_pos (hS p p.2).pos _

theorem factorization_valuationProduct (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (v : S → ℕ) (p : ℕ) :
    (valuationProduct S v).factorization p = if h : p ∈ S then v ⟨p,h⟩ else 0 := by
  classical
  rw [valuationProduct,Nat.factorization_prod_apply (α:=S) (fun q _ => pow_ne_zero _ (hS q q.2).ne_zero)]
  simp_rw [fun q : S => (hS q q.2).factorization_pow (k:=v q),Finsupp.single_apply]
  by_cases hp : p ∈ S
  · rw [dite_eq_left hp, Finset.sum_eq_single (⟨p,hp⟩ : S)]
    · simp
    · intro q _ hq
      exact ite_eq_right (fun he => hq (Subtype.ext he))
    · simp
  · rw [dite_eq_right hp]
    apply Finset.sum_eq_zero
    intro q _
    have hne : q.val ≠ p := by
      intro he
      apply hp
      rw [← he]
      exact q.2
    exact ite_eq_right hne

theorem valuationProduct_vector (S : Finset ℕ) {n : ℕ} (hn : n ≠ 0)
    (h : n.primeFactors ⊆ S) : valuationProduct S (valuationVector S n) = n := by
  calc
    _ = ∏ p ∈ S, p ^ n.factorization p := Finset.prod_attach S _
    _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      symm
      apply Finset.prod_subset h
      intro p _ hp
      rw [show n.factorization p = 0 from Finsupp.notMem_support_iff.mp hp,pow_zero]
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

/-- The arithmetic convolution becomes precisely the nonnegative
valuation-lattice coefficient recurrence D E = E_R. -/
theorem valuation_euler_recurrence {ι : Type*} [Fintype ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (e r : ArithmeticFunction ℤ)
    (h : (∑ i, divisorDelta (w i) (hw i).ne' 1) * e = r)
    (S : Finset ℕ) (hS : ∀ p ∈ S,p.Prime) (hW : ∀ i,(w i).primeFactors ⊆ S) :
    ∀ v : S → ℕ, (∑ i, if valuationVector S (w i) ≤ v
      then e (valuationProduct S (v - valuationVector S (w i))) else 0) =
      r (valuationProduct S v) := by
  classical
  intro v
  let n := valuationProduct S v
  have hn : n ≠ 0 := (valuationProduct_pos S hS v).ne'
  let ev : ArithmeticFunction ℤ →+ ℤ :=
    { toFun := fun g => g n, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have H := congrArg ev h
  rw [Finset.sum_mul,map_sum] at H
  change (∑ i, (divisorDelta (w i) (hw i).ne' 1 * e) n) = r n at H
  simp_rw [divisorDelta_mul,one_mul] at H
  refine (Finset.sum_congr rfl fun i _ => ?_).trans H
  have hdiv : w i ∣ n ↔ valuationVector S (w i) ≤ v := by
    rw [← Nat.factorization_le_iff_dvd (hw i).ne' hn]
    constructor
    · intro H p
      have hh := H p.val
      change ((w i).factorization p.val) ≤ n.factorization p.val at hh
      rwa [factorization_valuationProduct S hS v,dite_eq_left p.2] at hh
    · intro H p
      by_cases hp : p ∈ S
      · rw [factorization_valuationProduct S hS v, dite_eq_left hp]
        exact H ⟨p,hp⟩
      · have hz : (w i).factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (fun hh => hp (hW i hh))
        rw [hz]; exact Nat.zero_le _
  by_cases hp : valuationVector S (w i) ≤ v
  · rw [ite_eq_left hp, ite_eq_left (hdiv.mpr hp)]
    congr 1
    have hd := hdiv.mpr hp
    have hqn : n/w i ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (hw i)).ne'
    have hQ : (n/w i).primeFactors ⊆ S := by
      intro p hp
      by_contra ht
      have H := Nat.factorization_div hd
      have hh : (n/w i).factorization p = 0 := by
        rw [H,Finsupp.tsub_apply,factorization_valuationProduct S hS v,dite_eq_right ht,zero_tsub]
      exact (Finsupp.mem_support_iff.mp hp) hh
    rw [← valuationProduct_vector S hqn hQ]
    congr 1
    funext p
    change v p - (w i).factorization p = (n/w i).factorization p
    rw [Nat.factorization_div hd,Finsupp.tsub_apply,factorization_valuationProduct S hS v,dite_eq_left p.2]
  · rw [ite_eq_right hp, ite_eq_right (fun he => hp (hdiv.mp he))]

/-- The actual ordered-count problem produces an integral Euler coefficient
recurrence on a finite-dimensional nonnegative lattice. The packet giving
the right-hand side has total coefficient sum −1 before collection. -/
theorem normalized_counts_valuation_euler {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (A : Set ℕ) (hA : 0 ∈ A)
    (N C : ℕ) (hc : 0 < C) (hcount : ∀ n ≥ N, repCount w A n = C) :
    ∃ (B : PowerSeries ℤ) (hB : PowerSeries.constantCoeff B = 1)
      (E : Multiset (ℕ × ℤ)) (hE : ∀ a ∈ E, 0 < a.1) (S : Finset ℕ),
      (E.map Prod.snd).sum = -1 ∧
      (∀ p ∈ S, p.Prime) ∧ (∀ i,(w i).primeFactors ⊆ S) ∧
      (∀ a ∈ E,a.1.primeFactors ⊆ S) ∧
      (∀ v : S → ℕ,
        (∑ i, if valuationVector S (w i) ≤ v
          then integralEulerExponent (formalUnitOfSeries B hB)
            (valuationProduct S (v - valuationVector S (w i))) else 0) =
        ((E.attach.map (fun a =>
          divisorDelta a.val.1 (hE a.val a.2).ne' a.val.2)).sum) (valuationProduct S v)) ∧
      (∀ n p, p.Prime → p ∣ n → p ∉ S → integralEulerExponent (formalUnitOfSeries B hB) n = 0) := by
  obtain ⟨B,hB,E,hE,S,hs,H,hps,hwS,hpS,heS⟩ :=
    normalized_counts_Euler_prime_support w hw A hA N C hc hcount
  have hwS' (i : ι) : (w i).primeFactors ⊆ S := fun p hp => hwS i p hp
  have hpS' (a : ℕ × ℤ) (ha : a ∈ E) : a.1.primeFactors ⊆ S := fun p hp => hpS a ha p hp
  exact ⟨B,hB,E,hE,S,hs,hps,hwS',hpS',valuation_euler_recurrence w hw _ _ H S hps hwS',heS⟩

#print axioms normalized_counts_valuation_euler
#print axioms valuation_euler_recurrence
end KiwiLean.P3a
