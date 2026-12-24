import ExactEulerRationalRatio

namespace KiwiLean.P3a
open MvPowerSeries
open scoped BigOperators Classical
set_option maxHeartbeats 1300000

/-- Set to one the variables of the primes dividing the primitive base. -/
noncomputable def eraseBaseCoordinates {σ : Type*} (u : σ→₀ℕ) :
    MvPolynomial σ ℤ →+* MvPolynomial σ ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun p => if u p=0 then MvPolynomial.X p else 1)

theorem eraseBaseCoordinates_monomial {σ : Type*} [Fintype σ] (u a : σ→₀ℕ) (c : ℤ) :
    eraseBaseCoordinates u (MvPolynomial.monomial a c) =
      MvPolynomial.monomial (a.filter fun i => u i=0) c := by
  classical
  unfold eraseBaseCoordinates
  rw [MvPolynomial.eval₂Hom_monomial,MvPolynomial.monomial_eq]
  congr 1
  rw [Finsupp.prod_of_support_subset (s:=Finset.univ) a (Finset.subset_univ _) _
    (fun p _ => pow_zero _), Finsupp.prod_of_support_subset (s:=Finset.univ) _
    (Finset.subset_univ _) _ (fun p _ => pow_zero _)]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : u i=0 <;> simp [h]

theorem eraseBaseCoordinates_on_ray {σ : Type*} [Fintype σ]
    (u : σ→₀ℕ) (j : ℕ) (c : ℤ) :
    eraseBaseCoordinates u (MvPolynomial.monomial (j • u) c)=MvPolynomial.C c := by
  rw [eraseBaseCoordinates_monomial]
  have H : ((j • u).filter fun i => u i=0)=0 := by
    ext i
    by_cases h : u i=0 <;> simp [Finsupp.smul_apply,h]
  rw [H,MvPolynomial.monomial_zero']

theorem eraseBaseCoordinates_weight {ι : Type*} [Fintype ι]
    (S : Finset ℕ) (u : S→₀ℕ) (w k : ι→ℕ)
    (h : ∀ i,valuationMonomial S (w i)=k i • u) :
    eraseBaseCoordinates u (weightMvPolynomial S w)=MvPolynomial.C (Fintype.card ι:ℤ) := by
  classical
  rw [weightMvPolynomial,map_sum]
  simp_rw [h,eraseBaseCoordinates_on_ray]
  rw [Finset.sum_const,Finset.card_univ,←map_nsmul,nsmul_eq_mul,mul_one]

theorem cleared_euler_polynomial_erases_to_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (S : Finset ℕ) (u : S→₀ℕ) (m : ℕ)
    (w k : ι→ℕ) (hw : ∀ i,valuationMonomial S (w i)=k i • u)
    (E : MvPowerSeries S ℤ) (C Q : MvPolynomial S ℤ)
    (hC : (rayBinomial (m • u):MvPowerSeries S ℤ)*E=C)
    (hQ : (weightMvPolynomial S w : MvPowerSeries S ℤ)*E=Q) :
    eraseBaseCoordinates u C=0 := by
  have H : weightMvPolynomial S w * C = rayBinomial (m • u)*Q := by
    apply MvPolynomial.coe_injective
    rw [MvPolynomial.coe_mul,MvPolynomial.coe_mul,←hC,←hQ]
    ring
  have HT := congrArg (eraseBaseCoordinates u) H
  rw [map_mul,map_mul,eraseBaseCoordinates_weight S u w k hw] at HT
  have HU : eraseBaseCoordinates u (rayBinomial (m • u))=0 := by
    rw [rayBinomial,map_sub,map_one,eraseBaseCoordinates_on_ray,map_one,sub_self]
  rw [HU,zero_mul] at HT
  exact (mul_eq_zero.mp HT).resolve_left (fun hn => by
    have HN := congrArg MvPolynomial.constantCoeff hn
    simp at HN)

#print axioms cleared_euler_polynomial_erases_to_zero
end KiwiLean.P3a
