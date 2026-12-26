import KiwiLean.S0009.CoinStop
import Mathlib.Analysis.SpecificLimits.Basic

/-! The terminal time of a killed walk is geometric. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter MeasureTheory
open scoped Topology
open scoped ENNReal

def duration (n : ℕ) : Set Word := {w | w.length = n}

@[simp] lemma duration_zero : duration 0 = {[]} := by
  ext w
  simp [duration]

lemma duration_stop (n : ℕ) : Stop (duration n) := by
  intro u v hu hv
  have B : (u++v).length = n := hv
  rw [List.length_append,show u.length = n from hu] at B
  exact List.length_eq_zero_iff.mp (by omega)

lemma duration_branch (b : Bool) (n : ℕ) : branch (duration (n+1)) b = duration n := by
  ext w
  simp [branch,duration]

namespace Coin
variable (P : Coin)

lemma length_law (n : ℕ) :
    P.law (duration n) = ENNReal.ofReal (P.up + P.down)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [P.split (show [] ∉ duration (n+1) by simp [duration]),duration_branch,
      duration_branch,ih,←add_mul,←ENNReal.ofReal_add P.un P.dn,pow_succ']

lemma sum_law (A : Set Word) : P.law A = ∑' n : ℕ, P.law (A ∩ duration n) := by
  have E : A = ⋃ n : ℕ, A ∩ duration n := by ext w; simp [duration]
  have F : Pairwise (Function.onFun Disjoint (fun n => A ∩ duration n)) :=
    fun _ _ e => Set.disjoint_left.mpr fun w u v => e
      ((show w.length = _ from u.2).symm.trans v.2)
  exact (congrArg P.law E).trans (measure_iUnion F (fun _ => word_meas _))

lemma whole :
    P.law univ = (1-ENNReal.ofReal (P.up+P.down))⁻¹ := by
  rw [P.sum_law univ]
  simp only [univ_inter,length_law,ENNReal.tsum_geometric]

lemma is_finite (h : P.up+P.down < 1) : IsFiniteMeasure P.law := by
  constructor
  rw [P.whole]
  exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr h))

lemma whole_real :
    P.law.real univ = (1-(P.up+P.down))⁻¹ := by
  rw [measureReal_def,P.whole,ENNReal.toReal_inv,ENNReal.toReal_sub_of_le
    (ENNReal.ofReal_le_one.mpr P.total) ENNReal.one_ne_top,ENNReal.toReal_one,
    ENNReal.toReal_ofReal (add_nonneg P.un P.dn)]

lemma join_real {A : Set Word} (h : Stop A) (B : Set Word) :
    P.law.real (join A B) = P.law.real A * P.law.real B := by
  simp only [measureReal_def,P.join_law h,ENNReal.toReal_mul]

lemma split_real {A : Set Word} (h : Stop A) (e : [] ∉ A) :
    P.law.real A = P.up * P.law.real (branch A true) +
      P.down * P.law.real (branch A false) := by
  unfold Measure.real
  rw [P.split e,ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (P.finite (h.branch true))) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (P.finite (h.branch false))),ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal P.un,ENNReal.toReal_ofReal P.dn]

end Coin
end KiwiLean.S0009
