import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators

noncomputable def eulerDrop {K : Type*} [Field K] (P : K[X]) (k : ℕ) : K[X] :=
  X * P.derivative - C (k:K)*P

theorem eulerDrop_coeff {K : Type*} [Field K] (P : K[X]) (k n : ℕ) :
    (eulerDrop P k).coeff n = ((n:K)-k)*P.coeff n := by
  rw [eulerDrop,coeff_sub,coeff_C_mul,sub_mul]
  cases n with
  | zero => simp
  | succ n => rw [coeff_X_mul, coeff_derivative, mul_comm,Nat.cast_succ]

theorem eulerDrop_support {K : Type*} [Field K] [CharZero K] (P : K[X]) (k : ℕ) :
    (eulerDrop P k).support = P.support.erase k := by
  classical
  ext n
  rw [mem_support_iff,eulerDrop_coeff,mul_ne_zero_iff,sub_ne_zero,
    Finset.mem_erase,mem_support_iff]
  constructor
  · intro h
    exact ⟨fun he => h.1 (congrArg (fun n : ℕ => (n:K)) he),h.2⟩
  · intro h
    exact ⟨fun he => h.1 (Nat.cast_injective (R:=K) he),h.2⟩

theorem rootMultiplicity_eulerDrop_lower {K : Type*} [Field K] (P : K[X]) (k : ℕ)
    (a : K) (hQ : eulerDrop P k≠0) :
    P.rootMultiplicity a - 1≤(eulerDrop P k).rootMultiplicity a := by
  let m := P.rootMultiplicity a
  have H := pow_rootMultiplicity_dvd P a
  have hd : (X-C a)^(m-1)∣P.derivative := pow_sub_one_dvd_derivative_of_pow_dvd H
  have hP : (X-C a)^(m-1)∣P := (pow_dvd_pow _ (Nat.sub_le _ _)).trans H
  have he : (X-C a)^(m-1)∣eulerDrop P k :=
    dvd_sub (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_right hP _)
  exact (le_rootMultiplicity_iff hQ).mpr he

/-- At a nonzero root a lacunary polynomial has multiplicity strictly
less than the number of its nonzero terms. -/
theorem rootMultiplicity_lt_support_card {K : Type*} [Field K] [CharZero K]
    (P : K[X]) (hp : P≠0) (a : K) (ha : a≠0) :
    P.rootMultiplicity a < P.support.card := by
  classical
  have H (N : ℕ) (P : K[X]) (hP : P≠0) (hN : P.support.card=N) :
      P.rootMultiplicity a < N := by
    induction N using Nat.strong_induction_on generalizing P with
    | h N ih =>
      have hS : P.support.Nonempty := support_nonempty.mpr hP
      obtain ⟨k,hk⟩ := hS
      have hNp : 0<N := hN ▸ Finset.card_pos.mpr ⟨k,hk⟩
      by_cases h1 : N=1
      · have he : P.support={k} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hk,fun n hn => by
          have H' := Finset.card_eq_one.mp (hN.trans h1)
          obtain ⟨j,hj⟩ := H'
          rw [hj,Finset.mem_singleton] at hn hk
          exact hn.trans hk.symm⟩
        have hPr : ¬P.IsRoot a := by
          rw [IsRoot,eval_eq_sum,Polynomial.sum_def,he,Finset.sum_singleton]
          exact mul_ne_zero (mem_support_iff.mp hk) (pow_ne_zero _ ha)
        rw [rootMultiplicity_eq_zero hPr,h1]
        decide
      · let Q := eulerDrop P k
        have hs : Q.support.card=N-1 := by rw [eulerDrop_support,Finset.card_erase_of_mem hk,hN]
        have hQ : Q≠0 := by
          intro h
          rw [h,support_zero,Finset.card_empty] at hs
          omega
        have Hi := ih (N-1) (by omega) Q hQ hs
        have Hb := rootMultiplicity_eulerDrop_lower P k a hQ
        change P.rootMultiplicity a - 1≤Q.rootMultiplicity a at Hb
        omega
  exact H _ P hp rfl

theorem natDegree_le_support_product_of_root_cover (P : ℂ[X]) (hP : P≠0)
    (S : Finset ℂ) (hS : ∀ a∈P.roots, a∈S ∧ a≠0) :
    P.natDegree ≤ S.card*(P.support.card-1) := by
  classical
  rw [(IsAlgClosed.splits P).natDegree_eq_card_roots,
    ← Multiset.sum_count_eq_card (fun a ha => (hS a ha).1)]
  rw [←show (∑ _a∈S, (P.support.card-1)) = S.card*(P.support.card-1) by simp]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : a∈P.roots
  · rw [count_roots]
    have H := rootMultiplicity_lt_support_card P hP a (hS a ha).2
    omega
  · rw [Multiset.count_eq_zero_of_notMem ha]
    exact Nat.zero_le _

/-- A fixed finite family of nonzero certificate polynomials cannot cover
roots of arbitrarily high degree when the target support size stays bounded. -/
theorem natDegree_le_finite_certificate_cover {ι : Type*}
    (P : ℂ[X]) (hP : P≠0) (S : Finset ι) (D : ι→ℂ[X])
    (hD : ∀ i∈S,D i≠0)
    (h : ∀ z∈P.roots,z≠0 ∧ ∃ i∈S,(D i).IsRoot z) :
    P.natDegree ≤ ((∑ i∈S,(D i).natDegree))*(P.support.card-1) := by
  classical
  let T := S.biUnion fun i => (D i).roots.toFinset
  have H := natDegree_le_support_product_of_root_cover P hP T (fun z hz => by
    obtain ⟨hn,i,hi,hiz⟩ := h z hz
    exact ⟨Finset.mem_biUnion.mpr ⟨i,hi,Multiset.mem_toFinset.mpr ((mem_roots (hD i hi)).mpr hiz)⟩,hn⟩)
  apply H.trans
  apply Nat.mul_le_mul_right
  refine Finset.card_biUnion_le.trans ?_
  exact Finset.sum_le_sum (fun i _ => (Multiset.toFinset_card_le _).trans (card_roots' _))

#print axioms natDegree_le_finite_certificate_cover
#print axioms natDegree_le_support_product_of_root_cover
#print axioms rootMultiplicity_lt_support_card
end KiwiLean.P3a
