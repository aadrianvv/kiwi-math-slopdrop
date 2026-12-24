import EulerEraseBaseCoordinates
import EulerRatioFinitePacket

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical
set_option maxHeartbeats 1300000

theorem polyOrthantTail_eraseBase {σ : Type*} [Fintype σ]
    (u : σ→₀ℕ) (x : σ→ℕ) (hx : ∀ i, u i≠0 → x i=0)
    (C : MvPolynomial σ ℤ) :
    polynomialOrthantTail x (eraseBaseCoordinates u C) = polynomialOrthantTail x C := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum C]
  conv_rhs => rw [MvPolynomial.as_sum C]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [eraseBaseCoordinates_monomial,polynomialOrthantTail_monomial,polynomialOrthantTail_monomial]
  have H : x≤(⇑(a.filter fun i => u i=0)) ↔ x≤(⇑a) := by
    constructor <;> intro H i
    · by_cases hi : u i=0
      · simpa only [Finsupp.filter_apply,ite_eq_left hi] using H i
      · rw [hx i hi]
        exact Nat.zero_le _
    · by_cases hi : u i=0
      · simpa only [Finsupp.filter_apply,ite_eq_left hi] using H i
      · rw [hx i hi]
        exact Nat.zero_le _
  by_cases h : x≤(⇑a)
  · rw [ite_eq_left (H.mpr h),ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (H.mp h')),ite_eq_right h]

theorem coprime_order_euler_packet_tail_zero
    (S : Finset ℕ) (hS : ∀ p∈S,p.Prime)
    (u : S→₀ℕ) (C : MvPolynomial S ℤ) (L : Multiset (ℕ×ℤ))
    (hL : ∀ a∈L,0<a.1) (hLs : ∀ a∈L,a.1.primeFactors⊆S)
    (hLC : packetMvPolynomial S L=C) (hC : eraseBaseCoordinates u C=0)
    (n : ℕ) (hn : 0<n) (hcop : n.Coprime (valuationProduct S (⇑u))) :
    (L.map (fun a => if n∣a.1 then a.2 else 0)).sum=0 := by
  classical
  by_cases hnS : n.primeFactors⊆S
  · have hx (i : S) (hi : u i≠0) : valuationVector S n i=0 := by
      by_contra hne
      have hd : i.val∣n := Nat.dvd_of_factorization_pos hne
      have hd' : i.val∣valuationProduct S (⇑u) := by
        apply Nat.dvd_of_factorization_pos
        rw [factorization_valuationProduct S hS (⇑u),dite_eq_left i.property]
        exact hi
      have H := Nat.dvd_gcd hd hd'
      rw [show n.gcd (valuationProduct S (⇑u))=1 from hcop] at H
      exact (hS i i.property).ne_one (Nat.dvd_one.mp H)
    have H := polyOrthantTail_eraseBase u (valuationVector S n) hx C
    rw [hC,map_zero,←hLC,polynomialOrthantTail_packet] at H
    refine Eq.trans ?_ H.symm
    apply congrArg (fun E : Multiset ℤ => E.sum)
    apply Multiset.map_congr rfl
    intro a ha
    have H := valuationProduct_dvd_iff S hS (valuationVector S n) (hL a ha)
    rw [valuationProduct_vector S hn.ne' hnS] at H
    by_cases h : n∣a.1
    · rw [ite_eq_left h,ite_eq_left (H.mp h)]
    · rw [ite_eq_right h,ite_eq_right (fun hs => h (H.mpr hs))]
  · have hz (a : ℕ×ℤ) (ha : a∈L) : ¬n∣a.1 :=
      fun h => hnS ((Nat.primeFactors_mono h (hL a ha).ne').trans (hLs a ha))
    have H : L.map (fun a => if n∣a.1 then a.2 else 0) = L.map (fun _ => (0:ℤ)) :=
      Multiset.map_congr rfl (fun a ha => ite_eq_right (hz a ha))
    rw [H]
    simp

#print axioms coprime_order_euler_packet_tail_zero
end KiwiLean.P3a
