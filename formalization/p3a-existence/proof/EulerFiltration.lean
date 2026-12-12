import ExactDirichletReduction
namespace KiwiLean.P3a
open PowerSeries
open scoped BigOperators

/-- Formal units congruent to one through degree n−1. -/
def eulerFiltration (n : ℕ) : Subgroup (PowerSeries ℤ)ˣ where
  carrier := {u | (X : PowerSeries ℤ)^n ∣ (u : PowerSeries ℤ) - 1}
  one_mem' := by change _ ∣ (1 : PowerSeries ℤ) - 1; simp
  mul_mem' := by
    intro u v hu hv
    change (X : PowerSeries ℤ)^n ∣ ((u : PowerSeries ℤ)*(v : PowerSeries ℤ)) - 1
    rw [show (u : PowerSeries ℤ)*v - 1 = ((u : PowerSeries ℤ)-1)*v + ((v : PowerSeries ℤ)-1) by ring]
    exact dvd_add (dvd_mul_of_dvd_left hu _) hv
  inv_mem' := by
    intro u hu
    change (X : PowerSeries ℤ)^n ∣ (↑u⁻¹ : PowerSeries ℤ) - 1
    have H : ((u : PowerSeries ℤ)-1)*(↑u⁻¹ : PowerSeries ℤ) = 1 - (↑u⁻¹ : PowerSeries ℤ) := by
      rw [sub_mul,Units.mul_inv,one_mul]
    rw [← neg_sub, ← H]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left hu _)

theorem eulerFiltration_zero_below (n : ℕ) (u : eulerFiltration n) {j : ℕ} (hj : j < n) :
    PowerSeries.coeff j ((u : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = if j=0 then 1 else 0 := by
  have H := PowerSeries.X_pow_dvd_iff.mp u.2 j hj
  rw [map_sub,PowerSeries.coeff_one,sub_eq_zero] at H
  exact H

theorem filtration_coeff_mul {n : ℕ} (hn : 0 < n) (u v : eulerFiltration n) :
    PowerSeries.coeff n ((↑(u*v) : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      PowerSeries.coeff n ((u : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) +
      PowerSeries.coeff n ((v : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
  let U := ((u : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
  let V := ((v : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
  obtain ⟨p,hp⟩ := u.2
  obtain ⟨q,hq⟩ := v.2
  change U - 1 = X^n*p at hp
  change V - 1 = X^n*q at hq
  have hu : U = 1 + X^n*p := by rw [← hp]; ring
  have hv : V = 1 + X^n*q := by rw [← hq]; ring
  have hz : (PowerSeries.coeff n) (X^(n+n)*p*q : PowerSeries ℤ) = 0 := by
    rw [mul_assoc]
    exact PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _) n (by omega)
  change PowerSeries.coeff n (U*V) = PowerSeries.coeff n U + PowerSeries.coeff n V
  rw [hu,hv,show (1 + X^n*p)*(1 + X^n*q) = 1 + X^n*p + X^n*q + X^(n+n)*p*q by
    rw [pow_add]; ring]
  simp only [map_add,PowerSeries.coeff_one,ite_eq_right hn.ne',zero_add,hz,add_zero]

noncomputable def filtrationCoeffHom {n : ℕ} (hn : 0 < n) :
    eulerFiltration n →* Multiplicative ℤ where
  toFun := fun u => Multiplicative.ofAdd (PowerSeries.coeff n ((u : (PowerSeries ℤ)ˣ) : PowerSeries ℤ))
  map_one' := by
    change PowerSeries.coeff n (1 : PowerSeries ℤ) = 0
    rw [PowerSeries.coeff_one,ite_eq_right hn.ne']
  map_mul' := fun u v => congrArg Multiplicative.ofAdd (filtration_coeff_mul hn u v)

theorem binomialFormalUnit_mem_eulerFiltration (n : ℕ) (hn : 0 < n) :
    binomialFormalUnit n ∈ eulerFiltration n := by
  change (X : PowerSeries ℤ)^n ∣ (binomialFormalUnit n : PowerSeries ℤ) - 1
  rw [binomialFormalUnit_val n hn,sub_sub_cancel_left]
  exact dvd_neg.mpr dvd_rfl

theorem filtration_coeff_binomial_zpow {n : ℕ} (hn : 0 < n) (z : ℤ) :
    PowerSeries.coeff n (↑((binomialFormalUnit n)^z) : PowerSeries ℤ) = -z := by
  let u : eulerFiltration n := ⟨binomialFormalUnit n,binomialFormalUnit_mem_eulerFiltration n hn⟩
  have H := congrArg Multiplicative.toAdd (map_zpow (filtrationCoeffHom hn) u z)
  change PowerSeries.coeff n (↑((binomialFormalUnit n)^z) : PowerSeries ℤ) =
    z • PowerSeries.coeff n (binomialFormalUnit n : PowerSeries ℤ) at H
  rw [H,binomialFormalUnit_val n hn,map_sub,PowerSeries.coeff_one,PowerSeries.coeff_X_pow,
    ite_eq_right hn.ne',ite_eq_left rfl]
  simp

#print axioms filtration_coeff_binomial_zpow
end KiwiLean.P3a
