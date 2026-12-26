import Mathlib.Analysis.SpecialFunctions.Exp

/-! Stability of vacancy exponentiation under finite additive
logarithmic errors and a multiplicative heat-kernel error. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
namespace Polar

lemma sub_exp_abs {x ε : ℝ} (h : |x| ≤ ε) : |exp x-1| ≤ exp ε-1 := by
  obtain ⟨l,r⟩ := abs_le.mp h
  have B := Real.exp_le_exp.mpr r
  have K := Real.add_one_le_exp x
  have G := Real.add_one_le_exp ε
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma relative_exp_error {P v b y ε δ : ℝ}
    (a : |P / exp (-v) - 1| ≤ ε)
    (h : |v - b - y| ≤ δ) (k : 0 ≤ y) :
    |P / exp (-b) - exp (-y)| ≤ ε * exp δ + (exp δ - 1) := by
  let r := P / exp (-v)
  let x := -(v-b-y)
  have D : |x| ≤ δ := by simpa only [x,abs_neg] using h
  have U : exp x ≤ exp δ := Real.exp_le_exp.mpr ((le_abs_self x).trans D)
  have V : |exp (-y)| ≤ 1 := by
    rw [abs_of_pos (exp_pos _),exp_le_one_iff]
    linarith
  have E : P / exp (-b) - exp (-y) =
      ((r-1)*exp x + (exp x-1))*exp (-y) := by
    rw [show (r-1)*exp x + (exp x-1) = r*exp x-1 by ring,sub_mul,one_mul,mul_assoc,←exp_add]
    unfold r x
    rw [show -(v-b-y)+ -y = -v - -b by ring,exp_sub]
    field_simp
  rw [E,abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) V).trans ((abs_add_le _ _).trans ?_)
  rw [abs_mul,abs_of_pos (exp_pos x)]
  exact add_le_add (mul_le_mul a U (exp_pos _).le ((abs_nonneg _).trans a)) (sub_exp_abs D)

variable {ι : Type*} [Fintype ι]

theorem product_exp_error (v y : ι → ℝ) {P b ε δ : ℝ}
    (a : |P / exp (-(∑ i, v i)) - 1| ≤ ε)
    (h : ∀ i, |v i - b - y i| ≤ δ) (k : ∀ i, 0 ≤ y i) :
    |P / exp (-b)^Fintype.card ι - ∏ i, exp (-(y i))| ≤
      ε * exp (Fintype.card ι * δ) + (exp (Fintype.card ι * δ) - 1) := by
  have H := (Finset.abs_sum_le_sum_abs (fun i => v i - b - y i) Finset.univ).trans
    (Finset.sum_le_sum (fun i _ => h i))
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul] at H
  rw [←Real.exp_nat_mul,←Real.exp_sum,Finset.sum_neg_distrib,mul_neg]
  exact relative_exp_error a H (Finset.sum_nonneg fun i _ => k i)

end Polar
end KiwiLean.S0003
