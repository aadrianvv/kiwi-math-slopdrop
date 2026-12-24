import MahlerDigitSection
import Mathlib.Algebra.Polynomial.Degree.Operations

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical
set_option maxHeartbeats 1300000

noncomputable def digitSectionPolynomial {R : Type*} [Semiring R] (β j : ℕ)
    (P : R[X]) : R[X] :=
  ∑ n∈Finset.range (P.natDegree+1), Polynomial.monomial n (P.coeff (β*n+j))

theorem coeff_digitSectionPolynomial {R : Type*} [Semiring R]
    (β j : ℕ) (hβ : 0<β) (P : R[X]) (n : ℕ) :
    (digitSectionPolynomial β j P).coeff n = P.coeff (β*n+j) := by
  classical
  unfold digitSectionPolynomial
  rw [Polynomial.finsetSum_coeff]
  by_cases hn : n < P.natDegree+1
  · rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn), Polynomial.coeff_monomial]
    · simp
    · intro b _ hbn
      simp [Polynomial.coeff_monomial,hbn]
  · have H : P.coeff (β*n+j)=0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have hh := Nat.le_mul_of_pos_left n hβ
      omega
    rw [H]
    apply Finset.sum_eq_zero
    intro b hb
    have Hne : b≠n := fun h => hn (h ▸ Finset.mem_range.mp hb)
    simp [Polynomial.coeff_monomial,Hne]

theorem coe_digitSectionPolynomial {R : Type*} [Semiring R]
    (β j : ℕ) (hβ : 0<β) (P : R[X]) :
    (digitSectionPolynomial β j P : PowerSeries R) = digitSection β j (P:PowerSeries R) := by
  ext n
  rw [Polynomial.coeff_coe,coeff_digitSectionPolynomial _ _ hβ,coeff_digitSection,Polynomial.coeff_coe]

theorem digitSectionPolynomial_mul_natDegree_le {R : Type*} [Semiring R]
    (β j D : ℕ) (hβ : 0<β) (P K : R[X])
    (hP : P.natDegree≤D) (hK : K.natDegree≤(β-1)*D) :
    (digitSectionPolynomial β j (P*K)).natDegree ≤ D := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coeff_digitSectionPolynomial _ _ hβ]
  apply Polynomial.coeff_eq_zero_of_natDegree_lt
  have H := (Polynomial.natDegree_mul_le (p:=P) (q:=K)).trans (Nat.add_le_add hP hK)
  have he : D+(β-1)*D=β*D := by
    have ht : 1≤β := hβ
    have h' := Nat.sub_add_cancel ht
    calc D+(β-1)*D = ((β-1)+1)*D := by ring
         _ = _ := by rw [h']
  rw [he] at H
  exact H.trans_lt ((Nat.mul_lt_mul_of_pos_left hn hβ).trans_le (Nat.le_add_right _ _))

/-- The state vector can be recovered from its first bounded block of
coefficients whenever the common series has a unit constant term. -/
theorem polynomial_state_of_equal_prefix {R : Type*} [Ring R]
    (D : ℕ) (P Q : R[X]) (G : (PowerSeries R)ˣ)
    (hP : P.natDegree≤D) (hQ : Q.natDegree≤D)
    (h : ∀ n≤D, PowerSeries.coeff n ((P:PowerSeries R)*(G:PowerSeries R)) =
      PowerSeries.coeff n ((Q:PowerSeries R)*(G:PowerSeries R))) :
    P=Q := by
  have H : (PowerSeries.X:PowerSeries R)^(D+1) ∣ ((P:PowerSeries R)-(Q:PowerSeries R))*(G:PowerSeries R) := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro n hn
    rw [sub_mul,map_sub,h n (Nat.le_of_lt_succ hn),sub_self]
  have HH : (PowerSeries.X:PowerSeries R)^(D+1) ∣ ((P:PowerSeries R)-(Q:PowerSeries R)) := by
    have HM := dvd_mul_of_dvd_left H ((G⁻¹:(PowerSeries R)ˣ):PowerSeries R)
    rwa [mul_assoc,Units.mul_inv,mul_one] at HM
  ext n
  by_cases hn : n≤D
  · have HH0 := PowerSeries.X_pow_dvd_iff.mp HH n (Nat.lt_succ_of_le hn)
    rw [map_sub,Polynomial.coeff_coe,Polynomial.coeff_coe] at HH0
    exact sub_eq_zero.mp HH0
  · have hn' := lt_of_not_ge hn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP.trans_lt hn'),
      Polynomial.coeff_eq_zero_of_natDegree_lt (hQ.trans_lt hn')]

#print axioms digitSectionPolynomial_mul_natDegree_le
#print axioms polynomial_state_of_equal_prefix
end KiwiLean.P3a
