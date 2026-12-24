module

public import KiwiLean.SpeyerP2bcSupport.P2bRankTopComplete
public import KiwiLean.SpeyerP2aFullSupport.SpeyerActualDual

@[expose] public section
namespace KiwiLean.Speyer.Structure
open Matroid Polynomial Set
open scoped BigOperators Classical Polynomial

theorem actualG_coeff_zero_above_rank {E : Type*} [Finite E] (M : Matroid E) {i : ℕ}
    (hi : M.eRank.toNat < i) : (actualG M).coeff i=0 :=
  Cells.actualG_coeff_zero_above_rank M hi

theorem actualG_coeff_zero_above_corank {E : Type*} [Finite E] (M : Matroid E) {i : ℕ}
    (hi : M✶.eRank.toNat < i) : (actualG M).coeff i = 0 := by
  by_cases he : M.E=∅
  · rw [actualG,ite_eq_left he,coeff_one,ite_eq_right (by omega)]
  by_cases hc : cleanGround M
  · have hn := cleanGround_size_two hc (nonempty_iff_ne_empty.mpr he)
    have hD := actualG_coeff_zero_above_rank M✶ hi
    have hc' := cleanGround_dual hc
    rw [actualG,ite_eq_right (by simpa using he),ite_eq_left hc',gFromH_coeff,
      actualH_dual_clean M hc hn] at hD
    have h0 := (mul_eq_zero.mp hD).resolve_left (pow_ne_zero _ (by norm_num))
    rw [actualG,ite_eq_right he,ite_eq_left hc,gFromH_coeff,h0,mul_zero]
  · simp [actualG,he,hc]

noncomputable def nominalDegree {E : Type*} [Finite E] (M : Matroid E) : ℕ :=
  min M.eRank.toNat M✶.eRank.toNat

theorem actualG_coeff_zero_above_nominal {E : Type*} [Finite E] (M : Matroid E) {i : ℕ}
    (hi : nominalDegree M < i) : (actualG M).coeff i = 0 := by
  unfold nominalDegree at hi
  by_cases h : M.eRank.toNat ≤ M✶.eRank.toNat
  · rw [min_eq_left h] at hi
    exact actualG_coeff_zero_above_rank M hi
  · rw [min_eq_right (le_of_not_ge h)] at hi
    exact actualG_coeff_zero_above_corank M hi

#print axioms actualG_coeff_zero_above_rank
end KiwiLean.Speyer.Structure
