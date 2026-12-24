import ExactEulerBinomialDenominator

namespace KiwiLean.P3a
open MvPowerSeries
open scoped Classical

noncomputable def eulerRay {σ : Type*} (u : σ→₀ℕ) : MvPowerSeries σ ℤ :=
  fun a => if ∃ k : ℕ, k • u=a then 1 else 0

theorem eulerRay_coeff {σ : Type*} (u a : σ→₀ℕ) :
    coeff a (eulerRay u) = if ∃ k : ℕ, k • u=a then 1 else 0 := rfl

theorem eulerRay_positive_eq {σ : Type*} (u a : σ→₀ℕ) (ha : a≠0) :
    (∃ k : ℕ, k • u=a) ↔ u≤a ∧ ∃ k : ℕ, k • u=a-u := by
  constructor
  · rintro ⟨k,hk⟩
    cases k with
    | zero => exact (ha (by simpa using hk.symm)).elim
    | succ k =>
      rw [succ_nsmul] at hk
      refine ⟨?_, k, ?_⟩
      · rw [←hk]; exact le_add_left le_rfl
      · rw [←hk, add_tsub_cancel_right]
  · rintro ⟨hu,k,hk⟩
    exact ⟨k+1,by rw [succ_nsmul,hk,tsub_add_cancel_of_le hu]⟩

theorem eulerRay_inverse {σ : Type*} (u : σ→₀ℕ) (hu : u≠0) :
    ((1-MvPolynomial.monomial u (1:ℤ) : MvPolynomial σ ℤ):MvPowerSeries σ ℤ) *
      eulerRay u = 1 := by
  classical
  ext a
  change coeff a ((MvPolynomial.coeToMvPowerSeries.ringHom : MvPolynomial σ ℤ →+* MvPowerSeries σ ℤ) (1-MvPolynomial.monomial u 1) * eulerRay u) = coeff a 1
  rw [map_sub,map_one]
  change coeff a ((1 - ((MvPolynomial.monomial u (1:ℤ) : MvPolynomial σ ℤ):MvPowerSeries σ ℤ)) * eulerRay u) = coeff a 1
  rw [MvPolynomial.coe_monomial,
    sub_mul,one_mul,map_sub,coeff_monomial_mul,one_mul,coeff_one,eulerRay_coeff,eulerRay_coeff]
  by_cases ha : a=0
  · subst a
    have H : ¬u≤0 := fun h => hu ((le_antisymm h bot_le))
    rw [ite_eq_right H,ite_eq_left rfl,sub_zero,ite_eq_left ⟨0,zero_nsmul _⟩]
  · rw [ite_eq_right ha,eulerRay_positive_eq u a ha]
    by_cases h : u≤a
    · simp [h]
    · simp [h]

noncomputable def eulerRayProduct {σ : Type*} (L : Multiset (σ→₀ℕ)) :=
  (L.map eulerRay).prod

theorem eulerRayProduct_inverse {σ : Type*} (L : Multiset (σ→₀ℕ))
    (hL : ∀ u∈L,u≠0) :
    ((binomialDenom L : MvPolynomial σ ℤ):MvPowerSeries σ ℤ)*eulerRayProduct L=1 := by
  induction L using Multiset.induction_on with
  | empty => simp [binomialDenom,eulerRayProduct]
  | cons u L ih =>
    simp only [binomialDenom,eulerRayProduct,Multiset.map_cons,Multiset.prod_cons,
      MvPolynomial.coe_mul]
    rw [mul_mul_mul_comm,eulerRay_inverse u (hL u (by simp))]
    change 1*(((binomialDenom L : MvPolynomial σ ℤ):MvPowerSeries σ ℤ)*eulerRayProduct L) = _
    rw [one_mul]
    exact ih (fun v hv => hL v (Multiset.mem_cons_of_mem hv))

theorem Euler_eq_polynomial_mul_rays {σ : Type*} (L : Multiset (σ→₀ℕ))
    (hL : ∀ u∈L,u≠0) (P : MvPolynomial σ ℤ) (F : MvPowerSeries σ ℤ)
    (h : ((binomialDenom L : MvPolynomial σ ℤ):MvPowerSeries σ ℤ)*F=P) :
    F=(P : MvPowerSeries σ ℤ)*eulerRayProduct L := by
  have H := congrArg (· * eulerRayProduct L) h
  rw [mul_right_comm,eulerRayProduct_inverse L hL,one_mul] at H
  exact H

#print axioms Euler_eq_polynomial_mul_rays
end KiwiLean.P3a
