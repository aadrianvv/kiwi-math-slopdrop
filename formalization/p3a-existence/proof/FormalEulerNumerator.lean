import FiniteEulerNumerator
namespace KiwiLean.P3a
open Polynomial ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

noncomputable def polyFormalUnit (P : ℤ[X]) (h : P.coeff 0 = 1) :
    (PowerSeries ℤ)ˣ :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [Polynomial.constantCoeff_coe,h]; exact isUnit_one)).unit

@[simp] theorem coe_polyFormalUnit (P : ℤ[X]) (h : P.coeff 0 = 1) :
    (polyFormalUnit P h : PowerSeries ℤ) = P :=
  IsUnit.unit_spec _

theorem one_sub_pow_coeff0 (n : ℕ) (hn : 0 < n) :
    (1-X^n : ℤ[X]).coeff 0 = 1 := by simp [coeff_X_pow,Ne.symm hn.ne']

noncomputable def binomialFormalUnit (n : ℕ) : (PowerSeries ℤ)ˣ :=
  if h : 0 < n then polyFormalUnit (1-X^n) (one_sub_pow_coeff0 n h) else 1

noncomputable def cyclotomicFormalUnit (n : ℕ) : (PowerSeries ℤ)ˣ :=
  if h : 0 < n then polyFormalUnit (normalizedCyclotomic n) (normalizedCyclotomic_coeff_zero n h) else 1

theorem coe_binomialFormalUnit (n : ℕ) (hn : 0 < n) :
    (binomialFormalUnit n : PowerSeries ℤ) = ((1-X^n : ℤ[X]) : PowerSeries ℤ) := by
  simp only [binomialFormalUnit,dite_eq_left hn,coe_polyFormalUnit]

theorem coe_cyclotomicFormalUnit (n : ℕ) (hn : 0 < n) :
    (cyclotomicFormalUnit n : PowerSeries ℤ) = normalizedCyclotomic n := by
  simp only [cyclotomicFormalUnit,dite_eq_left hn,coe_polyFormalUnit]

/-- The same normalization gives Euler factors directly in the group of
integral formal units, so no rational-to-formal convergence premise is needed. -/
theorem normalizedCyclotomic_formal_euler (n : ℕ) (hn : 0 < n) :
    cyclotomicFormalUnit n =
      ∏ p ∈ n.divisorsAntidiagonal, binomialFormalUnit p.2 ^ μ p.1 := by
  refine (prod_eq_iff_prod_pow_moebius_eq.mp ?_ n hn).symm
  intro j hj
  apply Units.ext
  rw [← Units.coeHom_apply, map_prod]
  simp only [Units.coeHom_apply,coe_binomialFormalUnit j hj]
  rw [← normalizedCyclotomic_prod_divisors j hj]
  change ∏ i ∈ j.divisors, (cyclotomicFormalUnit i : PowerSeries ℤ) =
     (Polynomial.coeToPowerSeries.ringHom (R:=ℤ)) (∏ i ∈ j.divisors, normalizedCyclotomic i)
  rw [map_prod]
  exact Finset.prod_congr rfl fun i hi => coe_cyclotomicFormalUnit i (Nat.pos_of_mem_divisors hi)

noncomputable def formalEulerFactor (a : ℕ × ℤ) : (PowerSeries ℤ)ˣ :=
  binomialFormalUnit a.1 ^ a.2

theorem cyclotomic_product_formal_packets (D : Multiset ℕ) (hD : ∀ d ∈ D, 1 < d) :
    ∃ E : Multiset (ℕ × ℤ), (∀ a ∈ E, 0 < a.1) ∧ (E.map Prod.snd).sum = 0 ∧
      (((E.map formalEulerFactor).prod : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
        ((D.map (fun d => cyclotomic d ℤ)).prod : ℤ[X]) := by
  classical
  induction D using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp⟩
  | cons d D ih =>
    have hd := hD d (Multiset.mem_cons_self _ _)
    obtain ⟨E,hE,hsum,hprod⟩ := ih (fun n hn => hD n (Multiset.mem_cons_of_mem hn))
    let P := d.divisorsAntidiagonal.val.map (fun a => (a.2, μ a.1))
    have hP (a : ℕ × ℤ) (ha : a ∈ P) : 0 < a.1 := by
      obtain ⟨p,hp,rfl⟩ := Multiset.mem_map.mp ha
      exact Nat.pos_of_mem_divisors (Nat.snd_mem_divisors_of_mem_antidiagonal hp)
    have hPs : (P.map Prod.snd).sum = 0 := by
      dsimp only [P]
      rw [Multiset.map_map]
      change ∑ a ∈ d.divisorsAntidiagonal, μ a.1 = 0
      rw [Nat.sum_divisorsAntidiagonal (f:=fun a _ => μ a), ← coe_mul_zeta_apply,
        moebius_mul_coe_zeta, one_apply_ne hd.ne']
    have hPp : (P.map formalEulerFactor).prod = cyclotomicFormalUnit d := by
      rw [normalizedCyclotomic_formal_euler d (by omega)]
      dsimp only [P]
      rw [Multiset.map_map]
      rfl
    refine ⟨P+E,?_,?_,?_⟩
    · intro a ha
      exact (Multiset.mem_add.mp ha).elim (hP a) (hE a)
    · rw [Multiset.map_add, Multiset.sum_add, hPs, hsum, zero_add]
    · rw [Multiset.map_add, Multiset.prod_add, hPp, Units.val_mul, hprod,
        Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul,
        coe_cyclotomicFormalUnit d (by omega), normalizedCyclotomic, ite_eq_right hd.ne']

/-- The integral formal numerator divided by (1-X) has finite Euler support
with total exponent −1. -/
theorem torsion_quotient_formal_euler (R : ℤ[X]) (hR : R.coeff 0 = 1) (hR1 : R.eval 1 ≠ 0)
    (ht : ∀ y : ℂ, (R.map (algebraMap ℤ ℂ)).IsRoot y → ∃ n : ℕ, 0 < n ∧ y ^ n = 1) :
    ∃ E : Multiset (ℕ × ℤ), (∀ a ∈ E, 0 < a.1) ∧ (E.map Prod.snd).sum = -1 ∧
      (E.map formalEulerFactor).prod = polyFormalUnit R hR / binomialFormalUnit 1 := by
  obtain ⟨D,hD,hRp⟩ := torsion_polynomial_eq_cyclotomic_product R hR hR1 ht
  obtain ⟨E,hE,hs,h⟩ := cyclotomic_product_formal_packets D hD
  have he : (E.map formalEulerFactor).prod = polyFormalUnit R hR := by
    apply Units.ext
    rw [h, coe_polyFormalUnit, hRp]
  refine ⟨(1,-1) ::ₘ E, ?_, ?_, ?_⟩
  · intro a ha
    rcases Multiset.mem_cons.mp ha with rfl | hh
    · norm_num
    · exact hE a hh
  · simp [hs]
  · rw [Multiset.map_cons, Multiset.prod_cons, he, div_eq_mul_inv]
    simp [formalEulerFactor,mul_comm]

#print axioms torsion_quotient_formal_euler
end KiwiLean.P3a
