import KrullDivisibility
import Mathlib.RingTheory.MvPowerSeries.Trunc
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
namespace KiwiLean.P3a
open scoped BigOperators

noncomputable def truncationBox (σ : Type*) [Finite σ] (n : ℕ) : σ→₀ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => n)

@[simp] theorem truncationBox_apply (σ : Type*) [Finite σ] (n : ℕ) (i : σ) :
    truncationBox σ n i = n := by
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun _ : σ => n)) i

theorem mem_pow_of_truncation_box_zero {σ R : Type*} [Finite σ] [CommRing R]
    (I : Ideal (MvPolynomial σ R)) (hI : ∀ i, MvPolynomial.X i∈I)
    (n : ℕ) (P : MvPolynomial σ R)
    (hP : ∀ a ≤ truncationBox σ n, P.coeff a=0) : P∈I^n := by
  classical
  rw [P.as_sum]
  apply Ideal.sum_mem
  intro a ha
  have hn : ¬a≤truncationBox σ n := fun h =>
    (MvPolynomial.mem_support_iff.mp ha) (hP a h)
  obtain ⟨i,hi⟩ : ∃ i, n≤a i := by
    by_contra! h
    apply hn
    intro i
    rw [truncationBox_apply]
    exact (h i).le
  have hle : Finsupp.single i n≤a := by
    intro j
    by_cases hj : i=j
    · simpa only [hj,Finsupp.single_eq_same] using hi
    · rw [Finsupp.single_eq_of_ne (Ne.symm hj)]
      exact Nat.zero_le _
  have he : a-Finsupp.single i n+Finsupp.single i n=a := tsub_add_cancel_of_le hle
  rw [←show a-Finsupp.single i n+Finsupp.single i n = a from he,MvPolynomial.monomial_add_single]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (hI i) n)

/-- An integral formal quotient gives genuine finite witnesses modulo
arbitrarily high powers of any ideal containing the variables. -/
theorem polynomial_formal_divisibility_approximates {σ R : Type*} [Finite σ] [CommRing R]
    (I : Ideal (MvPolynomial σ R)) (hI : ∀ i,MvPolynomial.X i∈I)
    (P Q : MvPolynomial σ R) (F : MvPowerSeries σ R)
    (hF : (P : MvPowerSeries σ R)*F=Q) :
    ∀ n : ℕ, ∃ U : MvPolynomial σ R, Q-P*U∈I^n := by
  classical
  intro n
  let A := truncationBox σ n
  let B := A ⊔ P.support.sup id
  have hB : A≤B := le_sup_left
  have hp : MvPowerSeries.trunc' R B (P : MvPowerSeries σ R)=P := by
    ext d
    rw [MvPowerSeries.coeff_trunc', MvPolynomial.coeff_coe]
    by_cases hd : d≤B
    · rw [ite_eq_left hd]
    · rw [ite_eq_right hd]
      by_contra h
      have hh : d∈P.support := MvPolynomial.mem_support_iff.mpr (Ne.symm h)
      have hd' : d≤P.support.sup id := Finset.le_sup (f:=id) hh
      exact hd (hd'.trans le_sup_right)
  refine ⟨MvPowerSeries.trunc' R A F,mem_pow_of_truncation_box_zero I hI n _ ?_⟩
  intro a ha
  have H := MvPowerSeries.coeff_trunc'_mul_trunc'_eq_coeff_mul₂ B A (P : MvPowerSeries σ R) F
    (ha.trans hB) ha
  rw [hp,hF,MvPolynomial.coeff_coe] at H
  have HD := map_sub (MvPolynomial.coeffAddMonoidHom (R:=R) a) Q (P*MvPowerSeries.trunc' R A F)
  change (Q-P*MvPowerSeries.trunc' R A F).coeff a = Q.coeff a-(P*MvPowerSeries.trunc' R A F).coeff a at HD
  rw [HD]
  rw [H,sub_self]

/-- Every prime factor that divides a polynomial in the integral formal
series ring and whose constant term vanishes modulo a prime already
divides in the polynomial ring. -/
theorem polynomial_prime_dvd_of_formal_of_constant_dvd {σ : Type*} [Finite σ]
    (P Q : MvPolynomial σ ℤ) (hP : Prime P) (F : MvPowerSeries σ ℤ)
    (hF : (P : MvPowerSeries σ ℤ)*F=Q) (p : ℕ) (hp : p.Prime)
    (h0 : (p:ℤ) ∣ MvPolynomial.constantCoeff P) : P∣Q := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let : Fact (1<p) := ⟨hp.one_lt⟩
  let I := RingHom.ker ((Int.castRingHom (ZMod p)).comp (MvPolynomial.constantCoeff (σ:=σ)))
  have hI : I≠⊤ := RingHom.ker_ne_top _
  have hx (i : σ) : MvPolynomial.X i∈I := by
    change (((MvPolynomial.constantCoeff (MvPolynomial.X i : MvPolynomial σ ℤ)):ℤ):ZMod p)=0
    simp
  have hv : P∈I := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h0
  exact dvd_of_approx_mod_powers P Q hP I hI hv
    (polynomial_formal_divisibility_approximates I hx P Q F hF)

theorem formal_denominator_prime_constant_unit {σ : Type*} [Finite σ]
    (V Q : MvPolynomial σ ℤ) (hV : Prime V) (hn : ¬V∣Q)
    (F : MvPowerSeries σ ℤ) (h : (V : MvPowerSeries σ ℤ)*F=Q) :
    IsUnit (MvPolynomial.constantCoeff V) := by
  by_contra ht
  have H : (MvPolynomial.constantCoeff V).natAbs≠1 := fun he =>
    ht (Int.isUnit_iff_natAbs_eq.mpr he)
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd H
  have hd : (p:ℤ) ∣ MvPolynomial.constantCoeff V := by
    rw [←Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    exact hpd
  exact hn (polynomial_prime_dvd_of_formal_of_constant_dvd V Q hV F h p hp hd)

#print axioms formal_denominator_prime_constant_unit
#print axioms polynomial_prime_dvd_of_formal_of_constant_dvd
end KiwiLean.P3a
