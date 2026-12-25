import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Linarith

/-! Initial simplex chamber. Given positive simplex weights and exact
interpolation rows, explicit support coefficients leave all other rays
strictly inactive. Every feasible linear row is a convex combination of
the d+1 simplex polar vertices. -/
noncomputable section
namespace KiwiLean.R420.Wall
open scoped BigOperators
set_option autoImplicit false
variable {V I : Type*} [Fintype I] [DecidableEq I] {f : I→V}
    {w : I → ℝ} (pos : ∀ i, 0<w i) (one : ∑ i,w i=1)
    {r : I → V → ℝ}
    (interp : ∀ j i, i≠j → r j (f i)=1)
    (balance : ∀ j, ∑ i,w i*r j (f i)=0)

include pos one interp balance in
theorem simplex_missing (j : I) : r j (f j)=1-(w j)⁻¹ := by
  have rest : ∑ i ∈ Finset.univ.erase j,w i*r j (f i) = ∑ i ∈ Finset.univ.erase j,w i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [interp j i (Finset.mem_erase.mp hi).1,mul_one]
  have z := balance j
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j),rest] at z
  have wsum := Finset.sum_erase_add Finset.univ w (Finset.mem_univ j)
  rw [one] at wsum
  have eq : w j * (r j (f j)-1) = -1 := by linarith
  have div : r j (f j)-1 = - (w j)⁻¹ := by
    apply (mul_left_cancel₀ (pos j).ne')
    rw [eq,mul_neg,mul_inv_cancel₀ (pos j).ne']
  linarith

def startSupport (f : I→V) (r : I→V→ℝ) (v : V) : ℝ := by
  classical
  exact if v∈Set.range f then 1 else 1+∑ j, |r j v|

omit [DecidableEq I] in
theorem startSupport_positive (v : V) : 0<startSupport f r v := by
  classical
  unfold startSupport
  split
  · exact zero_lt_one
  exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => abs_nonneg _)

omit [DecidableEq I] in
theorem inactive_slack (j : I) {v : V} (hv : v∉Set.range f) :
    r j v < startSupport f r v := by
  classical
  unfold startSupport
  rw [ite_eq_right hv]
  have le : |r j v| ≤ ∑ i, |r i v| :=
    Finset.single_le_sum (fun i (_ : i∈Finset.univ) => abs_nonneg (r i v)) (Finset.mem_univ j)
  linarith [le_abs_self (r j v)]

include pos one interp balance in
theorem start_row_feasible (j : I) (inj : Function.Injective f) (v : V) :
    r j v ≤ startSupport f r v ∧ (r j v=startSupport f r v ↔ ∃ i, i≠j ∧ f i=v) := by
  classical
  by_cases hv : v∈Set.range f
  · obtain ⟨i,rfl⟩ := hv
    have e : startSupport f r (f i)=1 := by simp [startSupport]
    rw [e]
    by_cases h : i=j
    · subst i
      rw [simplex_missing pos one interp balance j]
      have p : 0 < (w j)⁻¹ := inv_pos.mpr (pos j)
      constructor
      · linarith
      constructor
      · intro contr
        linarith
      · rintro ⟨i,ni,e⟩
        exact False.elim (ni (inj e))
    · rw [interp j i h]
      exact ⟨le_rfl,fun _ => ⟨i,h,rfl⟩,fun _ => rfl⟩
  have lt := inactive_slack (r:=r) j hv
  exact ⟨lt.le,fun h => False.elim (lt.ne h),fun ⟨i,_,e⟩ => False.elim (hv ⟨i,e⟩)⟩

include pos one interp balance in
/-- All feasible rows are convex combinations of the designated simplex rows. -/
theorem simplex_row_decomp (H : Submodule ℝ (V→ℝ))
    (hr : ∀ j, r j ∈ H)
    (bal : ∀ a∈H, ∑ i,w i*a (f i)=0)
    (ext : ∀ a∈H, ∀ b∈H, (∀ i, a (f i)=b (f i)) → a=b)
    {a : V→ℝ} (ha : a∈H) (feas : ∀ i, a (f i)≤1) :
    ∃ c : I→ℝ, (∀ i, 0≤c i) ∧ ∑ i,c i=1 ∧ a=∑ i,c i • r i := by
  let c (i : I) := w i*(1-a (f i))
  have cn (i) : 0≤c i := mul_nonneg (pos i).le (sub_nonneg.mpr (feas i))
  have cs : ∑ i,c i=1 := by
    unfold c
    simp_rw [mul_sub,mul_one]
    rw [Finset.sum_sub_distrib,one,bal a ha,sub_zero]
  refine ⟨c,cn,cs,ext a ha _ (H.sum_mem fun i _=>H.smul_mem (c i) (hr i)) ?_⟩
  intro i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have rest : ∑ j ∈ Finset.univ.erase i,c j*r j (f i) = ∑ j ∈ Finset.univ.erase i,c j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [interp j i (Ne.symm (Finset.mem_erase.mp hj).1),mul_one]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),rest,
    simplex_missing pos one interp balance i,mul_sub,mul_one]
  have sum := Finset.sum_erase_add Finset.univ c (Finset.mem_univ i)
  rw [cs] at sum
  have ch : c i * (w i)⁻¹ = 1-a (f i) := by
    unfold c
    rw [mul_comm (w i),mul_assoc,mul_inv_cancel₀ (pos i).ne',mul_one]
  linarith

#print axioms start_row_feasible
#print axioms simplex_row_decomp
end KiwiLean.R420.Wall
