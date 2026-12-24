import CyclotomicRelativeDegree
namespace KiwiLean.P3a
open Polynomial
open scoped BigOperators IntermediateField

noncomputable def denseGeometricPolynomial {K : Type*} [Field K] (b : K) (p : ℕ) : K[X] :=
  ∑ i∈Finset.range p, monomial i (b^(p-1-i))

@[simp] theorem denseGeometricPolynomial_coeff {K : Type*} [Field K]
    (b : K) (p i : ℕ) :
    (denseGeometricPolynomial b p).coeff i = if i<p then b^(p-1-i) else 0 := by
  classical
  rw [denseGeometricPolynomial,finsetSum_coeff]
  simp only [coeff_monomial,Finset.sum_ite_eq',Finset.mem_range]

theorem denseGeometricPolynomial_monic_degree {K : Type*} [Field K]
    (b : K) (p : ℕ) (hp : 0<p) :
    (denseGeometricPolynomial b p).Monic ∧ (denseGeometricPolynomial b p).natDegree=p-1 := by
  have H : (denseGeometricPolynomial b p).natDegree ≤ p-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [denseGeometricPolynomial_coeff,ite_eq_right (by omega)]
  have he : (denseGeometricPolynomial b p).coeff (p-1)=1 := by
    rw [denseGeometricPolynomial_coeff,ite_eq_left (by omega),Nat.sub_self,pow_zero]
  have H' := le_natDegree_of_ne_zero (show (denseGeometricPolynomial b p).coeff (p-1)≠0 by rw [he]; exact one_ne_zero)
  have hd := le_antisymm H H'
  exact ⟨by rw [Monic,←coeff_natDegree,hd,he],hd⟩

theorem minpoly_dense_of_power_eq {K L : Type*} [Field K] [Field L] [Algebra K L]
    (x : L) (b : K) (p : ℕ) (hp : 0<p) (hb : b≠0)
    (hx : x^p=(algebraMap K L b)^p) (hne : x≠algebraMap K L b)
    (hdeg : (minpoly K x).natDegree=p-1) :
    ∀ i<p,(minpoly K x).coeff i≠0 := by
  have hroot : aeval x (denseGeometricPolynomial b p)=0 := by
    rw [denseGeometricPolynomial,map_sum]
    simp only [aeval_monomial,map_pow]
    have H := geom_sum₂_mul x (algebraMap K L b) p
    rw [hx,sub_self] at H
    simpa only [mul_comm] using (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr hne)
  have hmono := denseGeometricPolynomial_monic_degree b p hp
  have hm : minpoly K x = denseGeometricPolynomial b p := by
    have hi : IsIntegral K x := ⟨_,hmono.1,hroot⟩
    exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hmono.1 (minpoly.dvd K x hroot)
      (by rw [hmono.2,hdeg])).symm
  intro i hi
  rw [hm,denseGeometricPolynomial_coeff,ite_eq_left hi]
  exact pow_ne_zero _ hb

theorem coprime_prime_step_minpoly_dense (z : ℂ) (p d : ℕ) (hp : p.Prime) (hd : 0<d)
    (hz : IsPrimitiveRoot z (p*d)) (hcop : ¬p∣d) :
    ∀ i<p,(minpoly ℚ⟮z^p⟯ z).coeff i≠0 := by
  let K := ℚ⟮z^p⟯
  let ξ : K := IntermediateField.AdjoinSimple.gen ℚ (z^p)
  have hz0 : z≠0 := hz.ne_zero (Nat.mul_pos hp.pos hd).ne'
  have hξ : (algebraMap K ℂ) ξ=z^p := rfl
  have hξ0 : ξ≠0 := by
    intro he
    rw [he,map_zero] at hξ
    exact pow_ne_zero p hz0 hξ.symm
  have hdξ : ξ^d=1 := by
    apply FaithfulSMul.algebraMap_injective K ℂ
    rw [map_pow,map_one,hξ,←pow_mul,hz.pow_eq_one]
  let a := Nat.gcdA p d
  let b := Nat.gcdB p d
  have hcop' : p.Coprime d := (hp.coprime_iff_not_dvd).mpr hcop
  have hb : (p:ℤ)*a+(d:ℤ)*b=1 := by
    have H := Nat.gcd_eq_gcd_ab (x:=p) (y:=d)
    rw [hcop'.gcd_eq_one,Nat.cast_one] at H
    exact H.symm
  let β := ξ^a
  have hβ : β^p=ξ := by
    calc
      β^p = β^p*(ξ^d)^b := by rw [hdξ,one_zpow,mul_one]
      _ = ξ^((p:ℤ)*a+(d:ℤ)*b) := by
        dsimp only [β]
        rw [zpow_add₀ hξ0,zpow_mul,zpow_mul,zpow_natCast,zpow_natCast]
        congr 1
        rw [←zpow_natCast (ξ^a) p,←zpow_mul,mul_comm,zpow_mul,zpow_natCast]
      _ = ξ := by rw [hb,zpow_one]
  have hβd : β^d=1 := by
    change (ξ^a)^d=1
    rw [←zpow_natCast,←zpow_mul, mul_comm, zpow_mul, zpow_natCast,hdξ,one_zpow]
  have hne : z≠algebraMap K ℂ β := by
    intro he
    have H : z^d=1 := by
      rw [he,←map_pow,hβd,map_one]
    have H' := (hz.pow_eq_one_iff_dvd d).mp H
    have H'' := Nat.le_of_dvd hd H'
    exact (not_le_of_gt (by nlinarith [hp.one_lt] : d<p*d)) H''
  refine minpoly_dense_of_power_eq z β p hp.pos (zpow_ne_zero _ hξ0) ?_ hne ?_
  · rw [←map_pow,hβ,hξ]
  · have H := prime_step_minpoly_degree z p d hp hd hz
    rwa [ite_eq_right hcop] at H

#print axioms coprime_prime_step_minpoly_dense
#print axioms minpoly_dense_of_power_eq
end KiwiLean.P3a
