import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
noncomputable section
namespace KiwiLean.R033
open Finset
theorem selected_sum_difference {ι:Type*}[Fintype ι](p:ι→Prop)[DecidablePred p]
    (f g:ι→ℝ)(c:{i//¬p i}→ℝ)(same:∀i:Subtype p,f i=g i)
    (bound:∀i:{j//¬p j},f i-g i≤c i):
    (∑i,f i)-(∑i,g i)≤∑i,c i:=by
  rw [←Fintype.sum_subtype_add_sum_subtype p f,←Fintype.sum_subtype_add_sum_subtype p g]
  simp_rw [same]
  rw [add_sub_add_left_eq_sub,←Finset.sum_sub_distrib]
  exact Finset.sum_le_sum (fun i _=>bound i)
theorem two_bounds_difference {a b u v x:ℝ}(ha:|a|≤u*x)(hb:|b|≤v*x):
    a-b≤(v+u)*x:=by rw [add_mul];linarith only [ha,hb,le_abs_self a,neg_le_abs b]
#print axioms selected_sum_difference
#print axioms two_bounds_difference
end KiwiLean.R033
