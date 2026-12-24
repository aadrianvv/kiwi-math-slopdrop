import KiwiLean.S0002.PackedQBounds
import KiwiLean.S0002.OuterLaurentDegree

/-! True degree bound of the literal difference after inner packing. -/
namespace KiwiLean.S0002.PackedQBounds
open DenseLaurent DensePolyCertificate OuterPolynomial OuterLaurentDegree PackedQPolynomial

def LE.degreeBound : LE→ℕ
  | .base a => heightL a
  | .add a b => max a.degreeBound b.degreeBound
  | .mul a b => a.degreeBound+b.degreeBound
  | .scale k a => if k=intPair 0 then 0 else heightP k+a.degreeBound
  | .pow a n => n*a.degreeBound

theorem LE.degree_le (a : LE) (y : ℤ) : degL y a.run≤a.degreeBound := by
  induction a with
  | base a=>exact degL_height _ _
  | add a b ha hb=>exact (deg_addL _ _ _).trans (max_le_max ha hb)
  | mul a b ha hb=>exact (deg_mulL _ _ _).trans (Nat.add_le_add ha hb)
  | scale k a ha=>
    by_cases h : k=intPair 0
    · subst k
      simp [LE.run,LE.degreeBound,deg_scale_zero_int]
    · simp only [LE.run,LE.degreeBound,h,ite_false]
      exact (deg_scaleL _ _ _).trans (Nat.add_le_add (degP_height _ _) ha)
  | pow a n ha=>exact (deg_powL _ _ _).trans (Nat.mul_le_mul_left n ha)

def PE.degreeBound : PE→ℕ
  | .base a => a.length-1
  | .coeff a _ _ => a.degreeBound
  | .add a b => max a.degreeBound b.degreeBound
  | .mul a b => a.degreeBound+b.degreeBound
  | .scale _ a => a.degreeBound
  | .pow a n => n*a.degreeBound

theorem PE.degree_le (a : PE) (y : ℤ) : deg y a.run≤a.degreeBound := by
  induction a with
  | base a=>exact deg_base _ _
  | coeff a m im=>
    have H := (deg_coeff y a.run m).trans (a.degree_le y)
    have H' : max (deg y (coeffL a.run m).1) (deg y (coeffL a.run m).2)≤a.degreeBound := H
    cases im <;> simp only [PE.run,PE.degreeBound,Bool.false_eq_true,ite_false,ite_true] <;> omega
  | add a b ha hb=>exact (deg_add _ _ _).trans (max_le_max ha hb)
  | mul a b ha hb=>exact (deg_mul _ _ _).trans (Nat.add_le_add ha hb)
  | scale k a ha=>exact (deg_scale _ _ _).trans ha
  | pow a n ha=>exact (deg_pow _ _ _).trans (Nat.mul_le_mul_left n ha)

set_option maxHeartbeats 0 in
lemma difference_degree (y : ℤ) : OuterPolynomial.deg y difference≤96 := by
  rw [←difference_run]
  exact (differenceE.degree_le y).trans (by decide +kernel)

#print axioms difference_degree
end KiwiLean.S0002.PackedQBounds
