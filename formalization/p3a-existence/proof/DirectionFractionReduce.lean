import GroupedRayClearIdentity
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.MvPolynomial.Basic

namespace KiwiLean.P3a
open MvPowerSeries

theorem has_reduced_integral_fraction {A : Type*} [CommRing A] [IsDomain A] [GCDMonoid A]
    (F : A→+*ℤ) (D N : A) (hD : F D≠0) :
    ∃ (C d n : A), D=C*d ∧ N=C*n ∧ C≠0 ∧ 0<F d ∧ IsRelPrime d n := by
  let G := gcd D N
  obtain ⟨d,hde⟩ := gcd_dvd_left D N
  obtain ⟨n,hne⟩ := gcd_dvd_right D N
  have hG : G≠0 := by
    intro he
    rw [hde,show gcd D N=0 from he,zero_mul,map_zero] at hD
    exact hD rfl
  have hr : IsRelPrime d n := by
    intro a ha hb
    have H : G*a∣G := dvd_gcd (hde ▸ mul_dvd_mul_left G ha) (hne ▸ mul_dvd_mul_left G hb)
    obtain ⟨z,hz⟩ := H
    have eq : 1=a*z := by
      apply mul_left_cancel₀ hG
      rwa [mul_one,←mul_assoc]
    exact isUnit_of_dvd_one ⟨z,eq⟩
  have hd : F d≠0 := by
    intro he
    rw [hde,map_mul,he,mul_zero] at hD
    exact hD rfl
  by_cases h : 0<F d
  · exact ⟨G,d,n,hde,hne,hG,h,hr⟩
  · refine ⟨-G,-d,-n,by simpa only [neg_mul_neg] using hde,
      by simpa only [neg_mul_neg] using hne, neg_ne_zero.mpr hG,?_ ,?_⟩
    · rw [map_neg]
      omega
    · intro a ha hb
      exact @hr a (dvd_neg.mp ha) (dvd_neg.mp hb)

theorem reduce_ray_fraction {σ : Type*} [GCDMonoid (MvPolynomial σ ℤ)]
    (D N : MvPolynomial σ ℤ) (G : MvPowerSeries σ ℤ)
    (hD : MvPolynomial.eval (fun _ => (1:ℤ)) D≠0)
    (h : (D:MvPowerSeries σ ℤ)*G=N) :
    ∃ d n : MvPolynomial σ ℤ, d∣D ∧
      0<MvPolynomial.eval (fun _ => (1:ℤ)) d ∧ IsRelPrime d n ∧
      (d:MvPowerSeries σ ℤ)*G=n := by
  obtain ⟨C,d,n,hDe,hN,hC,hd,hrel⟩ :=
    has_reduced_integral_fraction (MvPolynomial.eval (fun _ => (1:ℤ))) D N hD
  have hC' : (C:MvPowerSeries σ ℤ)≠0 := by
    intro h0
    exact hC (MvPolynomial.coe_injective σ ℤ (h0.trans MvPolynomial.coe_zero.symm))
  rw [hDe,hN,MvPolynomial.coe_mul,MvPolynomial.coe_mul,mul_assoc] at h
  exact ⟨d,n,⟨C,hDe.trans (mul_comm C d)⟩,hd,hrel,mul_left_cancel₀ hC' h⟩

#print axioms reduce_ray_fraction
end KiwiLean.P3a
