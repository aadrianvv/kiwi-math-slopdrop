import EulerDisjointRaySeries
import DirectionProjection
import Mathlib.Algebra.Ring.GeomSum

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical

noncomputable def rayBinomial {σ : Type*} (v : σ→₀ℕ) : MvPolynomial σ ℤ :=
  1-MvPolynomial.monomial v 1

noncomputable def rayFiniteNumerator {σ : Type*} (w v : σ→₀ℕ) (c : ℤ)
    (n : ℕ) : MvPolynomial σ ℤ :=
  MvPolynomial.monomial w c * (∑ j∈Finset.range n,(MvPolynomial.monomial v 1)^j)

theorem rayMonomial_pow {σ : Type*} (v : σ→₀ℕ) (n : ℕ) :
    (MvPolynomial.monomial v (1:ℤ))^n=MvPolynomial.monomial (n • v) 1 := by
  induction n with
  | zero => simp [MvPolynomial.monomial_zero']
  | succ n ih => rw [pow_succ,ih,MvPolynomial.monomial_mul_monomial,one_mul,succ_nsmul]

theorem weightedEulerRay_clear_multiple {σ : Type*} (w v : σ→₀ℕ) (c : ℤ)
    (hv : v≠0) (n : ℕ) :
    ((rayBinomial (n • v) : MvPolynomial σ ℤ):MvPowerSeries σ ℤ)*weightedEulerRay w v c
      = rayFiniteNumerator w v c n := by
  let A := MvPolynomial.monomial v (1:ℤ)
  let G := ∑ j∈Finset.range n,A^j
  have H : rayBinomial (n • v) = G*(1-A) := by
    rw [rayBinomial,←rayMonomial_pow]
    exact (geom_sum_mul_neg A n).symm
  rw [H,weightedEulerRay,ite_eq_right hv,MvPolynomial.coe_mul,rayFiniteNumerator,MvPolynomial.coe_mul,
    MvPolynomial.coe_monomial]
  rw [mul_assoc]
  change ((G:MvPolynomial σ ℤ):MvPowerSeries σ ℤ)*(((1-A:MvPolynomial σ ℤ):MvPowerSeries σ ℤ)*
    (monomial w c*eulerRay v))=monomial w c*(G:MvPowerSeries σ ℤ)
  rw [mul_left_comm _ (monomial w c),eulerRay_inverse v hv,mul_one,mul_comm]

theorem raySeries_group_clear {σ ι : Type*} (I : Finset ι)
    (w v : ι→σ→₀ℕ) (c : ι→ℤ) (n : ι→ℕ) (U : σ→₀ℕ)
    (hv : ∀ i∈I,v i≠0) (hu : ∀ i∈I,n i • v i=U) :
    ((rayBinomial U : MvPolynomial σ ℤ):MvPowerSeries σ ℤ)*
      (∑ i∈I,weightedEulerRay (w i) (v i) (c i)) =
      (∑ i∈I,rayFiniteNumerator (w i) (v i) (c i) (n i):MvPolynomial σ ℤ) := by
  classical
  rw [Finset.mul_sum]
  change _ = (MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial σ ℤ →+* MvPowerSeries σ ℤ) _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←hu i hi,weightedEulerRay_clear_multiple _ _ _ (hv i hi)]
  rfl

#print axioms raySeries_group_clear
end KiwiLean.P3a
