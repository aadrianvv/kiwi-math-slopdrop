module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open scoped BigOperators

/-- A convex combination attains a cap's maximum exactly when every vertex
with positive weight attains that maximum. This transfers one active face
from the polytope to a condition on its basis vertices. -/
theorem affine_active_convex_support {A : Type*} (s : Finset A) (w b : A→ℝ) (c : ℝ)
    (hw : ∀ a∈s, 0≤w a) (hn : ∑ a∈s,w a=1)
    (hb : ∀ a∈s,b a≤c) :
    (∑ a∈s,w a*b a)=c ↔ ∀ a∈s,0<w a → b a=c := by
  have H (a : A) (ha : a∈s) : 0≤w a*(c-b a) :=
    mul_nonneg (hw a ha) (sub_nonneg.mpr (hb a ha))
  have J : ∑ a∈s,w a*(c-b a)=c-(∑ a∈s,w a*b a) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib,←Finset.sum_mul,hn,one_mul]
  constructor
  · intro h a ha hwa
    have Z : ∑ a∈s,w a*(c-b a)=0 := by rw [J,h,sub_self]
    have K := (Finset.sum_eq_zero_iff_of_nonneg H).mp Z a ha
    have E := (mul_eq_zero.mp K).resolve_left hwa.ne'
    linarith
  · intro h
    have Z : ∑ a∈s,w a*(c-b a)=0 := by
      apply Finset.sum_eq_zero
      intro a ha
      by_cases hp : 0<w a
      · rw [h a ha hp,sub_self,mul_zero]
      · have hZ : w a=0 := by linarith [hw a ha]
        rw [hZ,zero_mul]
    linarith
#print axioms affine_active_convex_support
end KiwiLean.Speyer.Structure.Penultimate
