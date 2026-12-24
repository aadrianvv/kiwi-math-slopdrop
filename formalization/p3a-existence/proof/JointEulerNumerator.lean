import FormalEulerNumerator
namespace KiwiLean.P3a
open Polynomial ArithmeticFunction
open scoped BigOperators ArithmeticFunction.Moebius

theorem cyclotomic_product_joint_packets (D : Multiset ℕ) (hD : ∀ d ∈ D, 1 < d) :
    ∃ E : Multiset (ℕ × ℤ), (∀ a ∈ E, 0 < a.1) ∧ (E.map Prod.snd).sum = 0 ∧
      (((E.map formalEulerFactor).prod : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
        ((D.map (fun d => cyclotomic d ℤ)).prod : ℤ[X]) ∧
       (E.map eulerBinomial).prod = algebraMap ℤ[X] (RatFunc ℤ) (D.map (fun d => cyclotomic d ℤ)).prod := by
  classical
  induction D using Multiset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simp, by simp⟩
  | cons d D ih =>
    have hd := hD d (Multiset.mem_cons_self _ _)
    obtain ⟨E,hE,hsum,hprod,hrat⟩ := ih (fun n hn => hD n (Multiset.mem_cons_of_mem hn))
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
    have hPr : (P.map eulerBinomial).prod = algebraMap ℤ[X] (RatFunc ℤ) (cyclotomic d ℤ) := by
      rw [← show normalizedCyclotomic d = cyclotomic d ℤ from ite_eq_right hd.ne',
        normalizedCyclotomic_euler d (by omega)]
      dsimp only [P]
      rw [Multiset.map_map]
      rfl
    refine ⟨P+E,?_,?_,?_,?_⟩
    · intro a ha
      exact (Multiset.mem_add.mp ha).elim (hP a) (hE a)
    · rw [Multiset.map_add, Multiset.sum_add, hPs, hsum, zero_add]
    · rw [Multiset.map_add, Multiset.prod_add, hPp, Units.val_mul, hprod,
        Multiset.map_cons, Multiset.prod_cons, Polynomial.coe_mul,
        coe_cyclotomicFormalUnit d (by omega), normalizedCyclotomic, ite_eq_right hd.ne']
    · rw [Multiset.map_add, Multiset.prod_add, hPr, hrat, Multiset.map_cons, Multiset.prod_cons, map_mul]

/-- The integral formal numerator divided by (1-X) has finite Euler support
with total exponent −1. -/
theorem torsion_quotient_joint_euler (R : ℤ[X]) (hR : R.coeff 0 = 1) (hR1 : R.eval 1 ≠ 0)
    (ht : ∀ y : ℂ, (R.map (algebraMap ℤ ℂ)).IsRoot y → ∃ n : ℕ, 0 < n ∧ y ^ n = 1) :
    ∃ E : Multiset (ℕ × ℤ), (∀ a ∈ E, 0 < a.1) ∧ (E.map Prod.snd).sum = -1 ∧
      (E.map formalEulerFactor).prod = polyFormalUnit R hR / binomialFormalUnit 1 ∧
      (E.map eulerBinomial).prod = algebraMap ℤ[X] (RatFunc ℤ) R /
        algebraMap ℤ[X] (RatFunc ℤ) (1-X) := by
  obtain ⟨D,hD,hRp⟩ := torsion_polynomial_eq_cyclotomic_product R hR hR1 ht
  obtain ⟨E,hE,hs,h,hrat⟩ := cyclotomic_product_joint_packets D hD
  have he : (E.map formalEulerFactor).prod = polyFormalUnit R hR := by
    apply Units.ext
    rw [h, coe_polyFormalUnit, hRp]
  refine ⟨(1,-1) ::ₘ E, ?_, ?_, ?_, ?_⟩
  · intro a ha
    rcases Multiset.mem_cons.mp ha with rfl | hh
    · norm_num
    · exact hE a hh
  · simp [hs]
  · rw [Multiset.map_cons, Multiset.prod_cons, he, div_eq_mul_inv]
    simp [formalEulerFactor,mul_comm]
  · rw [Multiset.map_cons, Multiset.prod_cons, hrat, ← hRp, div_eq_mul_inv]
    simp [eulerBinomial,mul_comm]

#print axioms torsion_quotient_joint_euler
end KiwiLean.P3a
