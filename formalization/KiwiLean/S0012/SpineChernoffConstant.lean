import KiwiLean.S0012.SpineProbabilistic
import Mathlib.Analysis.SpecificFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

theorem k_geometric_bound (q : ℝ) (hq : 0≤q) (hq' : q<1) (k : ℕ) :
    (k:ℝ)*q^k≤1/(1-q) := by
  calc
    _ = ∑ _j∈Finset.range k,q^k := by simp
    _ ≤ ∑ j∈Finset.range k,q^j := by
      apply Finset.sum_le_sum
      intro j hj
      exact pow_le_pow_of_le_one hq hq'.le (Finset.mem_range.mp hj).le
    _ ≤ 1/(1-q) := by
      have H := (summable_geometric_of_lt_one hq hq').sum_le_tsum (Finset.range k) (fun _ _=>by positivity)
      rw [tsum_geometric_of_lt_one hq hq'] at H
      simpa [one_div] using H

theorem lower_tail_scalar_uniform (r : ℝ) (hr : 0<r) (hr' : r<1) :
    ∃ β C : ℝ, 0<β ∧ 0≤C ∧ ∀ k : ℕ, 0<k →
      (k:ℝ)*(r^(k-1)/Real.exp (-β*(k:ℝ)))≤C := by
  let β := -Real.log r/2
  have hp : 0<β := by dsimp [β]; linarith [Real.log_neg hr hr']
  let q := Real.exp (-β)
  have hq : 0<q := Real.exp_pos _
  have hq' : q<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hp)
  have rQ : r=q^2 := by
    unfold q
    rw [←Real.exp_nat_mul]
    have E : ((2:ℕ):ℝ)*(-β)=Real.log r := by dsimp [β]; push_cast; ring
    rw [E,Real.exp_log hr]
  let C := (1/r)*(1/(1-q))
  have hC : 0≤C := by positivity
  refine ⟨β,C,hp,hC,fun k hk=>?_⟩
  have e : r^(k-1)/Real.exp (-β*(k:ℝ))=q^k/r := by
    have H : r^(k-1)*r=r^k := by rw [←pow_succ,Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk.ne')]
    have Q : Real.exp (-β*(k:ℝ))=q^k := by unfold q; rw [←Real.exp_nat_mul,mul_comm]
    rw [Q]
    apply (div_eq_div_iff (pow_ne_zero _ hq.ne') hr.ne').mpr
    rw [H,rQ,pow_two,mul_pow]
  rw [e]
  calc
    _ = (1/r)*((k:ℝ)*q^k) := by ring
    _ ≤ C := mul_le_mul_of_nonneg_left (k_geometric_bound q hq.le hq' k) (by positivity)

#print axioms k_geometric_bound
#print axioms lower_tail_scalar_uniform
end
end KiwiLean.S0012
