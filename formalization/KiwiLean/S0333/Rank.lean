module

public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace KiwiLean.S0333

open scoped BigOperators

noncomputable section

def rankExcursionSuccess (K : ℕ) (rho : ℝ) : ℝ :=
  (rho ^ (K - 1) - rho ^ K) / (1 - rho ^ K)

theorem rankExcursionSuccess_eq_geometric {K : ℕ} (hK : 1 ≤ K)
    {rho : ℝ} (hrho0 : 0 < rho) (hrho1 : rho < 1) :
    rankExcursionSuccess K rho = rho ^ (K - 1) / ∑ i ∈ Finset.range K, rho ^ i := by
  have hK0 : K ≠ 0 := by omega
  have hpow : rho ^ K < 1 := pow_lt_one₀ hrho0.le hrho1 hK0
  have hrho1' : rho - 1 ≠ 0 := sub_ne_zero.mpr hrho1.ne
  have hgeom : (∑ i ∈ Finset.range K, rho ^ i) = (1 - rho ^ K) / (1 - rho) := by
    rw [geom_sum_eq hrho1.ne]
    field_simp [hrho1']
    ring
  rw [rankExcursionSuccess, hgeom]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK0
  rw [Nat.succ_sub_one]
  have hdenK : 1 - rho ^ k.succ ≠ 0 := sub_ne_zero.mpr hpow.ne'
  have hden1 : 1 - rho ≠ 0 := sub_ne_zero.mpr hrho1.ne'
  field_simp [hdenK, hden1]
  rw [pow_succ]
  ring

theorem rankExcursionSuccess_le {K : ℕ} (hK : 1 ≤ K)
    {rho : ℝ} (hrho0 : 0 < rho) (hrho1 : rho < 1) :
    rankExcursionSuccess K rho ≤ rho ^ (K - 1) := by
  rw [rankExcursionSuccess_eq_geometric hK hrho0 hrho1]
  have hsum0 : 0 < ∑ i ∈ Finset.range K, rho ^ i := by
    apply Finset.sum_pos
    · intro i _
      exact pow_pos hrho0 i
    · exact Finset.nonempty_range_iff.mpr (by omega)
  have hsum1 : 1 ≤ ∑ i ∈ Finset.range K, rho ^ i := by
    have h := Finset.single_le_sum
      (s := Finset.range K) (f := fun i => rho ^ i)
      (fun i _ => (pow_pos hrho0 i).le)
      (show 0 ∈ Finset.range K from Finset.mem_range.mpr (by omega))
    simpa using h
  apply (div_le_iff₀ hsum0).mpr
  have hpow : 0 ≤ rho ^ (K - 1) := (pow_pos hrho0 _).le
  calc
    rho ^ (K - 1) = rho ^ (K - 1) * 1 := (mul_one _).symm
    _ ≤ rho ^ (K - 1) * ∑ i ∈ Finset.range K, rho ^ i :=
      mul_le_mul_of_nonneg_left hsum1 hpow

theorem rankExcursionSuccess_one_half_le {K : ℕ} (hK : 1 ≤ K) :
    rankExcursionSuccess K (1 / 2) ≤ (1 / 2) ^ (K - 1) := by
  exact rankExcursionSuccess_le hK (by norm_num) (by norm_num)

end

end KiwiLean.S0333
