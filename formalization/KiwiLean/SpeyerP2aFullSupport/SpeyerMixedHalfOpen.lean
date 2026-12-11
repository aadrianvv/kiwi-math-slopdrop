module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedOrthantSum
public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedNormalPeriod

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Filter Set
open scoped BigOperators Topology MonoidAlgebra Classical
variable {G I : Type*} [CommGroup G] [Fintype I] [DecidableEq I]

noncomputable def axisOffset (h : I → ℝ) : AxisGroup I :=
  Multiplicative.ofAdd (fun i => if 0 < h i then 0 else 1)

theorem half_open_integer (a : ℤ) (t : ℝ) (_ht : t≠0) :
    ((if 0 < t then 0 else 1 : ℤ) ≤ a) ↔ lexPositive (a : ℝ) t := by
  by_cases H : 0 < t
  · rw [ite_eq_left H]
    change 0 ≤ a ↔ 0 < (a:ℝ) ∨ ((a:ℝ)=0 ∧ 0<t)
    simp only [H,and_true,Int.cast_pos,Int.cast_eq_zero]
    omega
  · rw [ite_eq_right H]
    change 1 ≤ a ↔ 0 < (a:ℝ) ∨ ((a:ℝ)=0 ∧ 0<t)
    simp only [H,and_false,or_false,Int.cast_pos]
    omega

theorem orthant_term_eq_lex_indicator (c : AxisGroup I ≃* G) (h : I → ℝ)
    (hh : ∀ i, h i≠0) (x : G) :
    orthantTerm c (c (axisOffset h)) x =
      if ∀ i, lexPositive ((c.symm x).toAdd i : ℝ) (h i) then 1 else 0 := by
  have E : latticeExtend c.toMonoidHom (axisIndicator (I:=I) ∅) ((c (axisOffset h))⁻¹*x) =
      axisIndicator ∅ ((axisOffset h)⁻¹*c.symm x) := by
    have H : ((c (axisOffset h))⁻¹*x) = c (((axisOffset h)⁻¹*c.symm x)) := by simp
    rw [H]
    exact latticeExtend_image c.toMonoidHom c.injective _ _
  rw [show orthantTerm c (c (axisOffset h)) x =
      (characterG (c (axisOffset h)) • latticeExtend c.toMonoidHom (axisIndicator (I:=I) ∅)) x from rfl,
    characterG,single_smul_apply,one_mul,E]
  have H (i : I) : 0 ≤ (((axisOffset h)⁻¹*c.symm x).toAdd i) ↔
      lexPositive ((c.symm x).toAdd i : ℝ) (h i) := by
    change 0 ≤ -(if 0<h i then 0 else 1) + (c.symm x).toAdd i ↔ _
    rw [add_comm,←sub_eq_add_neg,sub_nonneg]
    exact half_open_integer _ _ (hh i)
  simp only [axisIndicator,Finset.notMem_empty,ite_false,H]

#print axioms orthant_term_eq_lex_indicator
end KiwiLean.Speyer.Structure.Cells
