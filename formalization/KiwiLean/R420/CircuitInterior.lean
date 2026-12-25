import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! A circuit's two interior simplices are not contained in any exterior
supporting facet. Feasibility gives nonnegative slacks; signed circuit
balance forces every slack in the circuit to vanish if either side does. -/
namespace KiwiLean.R420.Wall
open scoped BigOperators
set_option autoImplicit false
variable {V : Type*} [DecidableEq V]

theorem circuit_slack_zero {D M : Finset V} (dis : Disjoint D M)
    (c s : V → ℝ) (bal : ∑ i ∈ D ∪ M, c i*s i = 0)
    (cd : ∀ i∈D, c i<0) (cm : ∀ i∈M, 0<c i)
    (nonneg : ∀ i∈D∪M, 0≤s i) :
    ((∀ i∈D, s i=0) → ∀ i∈D∪M, s i=0) ∧
    ((∀ i∈M, s i=0) → ∀ i∈D∪M, s i=0) := by
  rw [Finset.sum_union dis] at bal
  have posM (i) (hi : i∈M) : 0≤c i*s i :=
    mul_nonneg (cm i hi).le (nonneg i (Finset.mem_union_right _ hi))
  have negD (i) (hi : i∈D) : c i*s i≤0 :=
    mul_nonpos_of_nonpos_of_nonneg (cd i hi).le (nonneg i (Finset.mem_union_left _ hi))
  constructor
  · intro zd i hi
    rcases Finset.mem_union.mp hi with hd|hm
    · exact zd i hd
    have dsum : ∑ j ∈ D, c j*s j = 0 := Finset.sum_eq_zero (fun j hj => by rw [zd j hj,mul_zero])
    rw [dsum,zero_add] at bal
    have e := (Finset.sum_eq_zero_iff_of_nonneg posM).mp bal i hm
    exact (mul_eq_zero.mp e).resolve_left (cm i hm).ne'
  · intro zm i hi
    rcases Finset.mem_union.mp hi with hd|hm
    · have msum : ∑ j ∈ M, c j*s j = 0 := Finset.sum_eq_zero (fun j hj => by rw [zm j hj,mul_zero])
      rw [msum,add_zero] at bal
      have e : ∑ j ∈ D, -(c j*s j) = 0 := by rw [Finset.sum_neg_distrib,bal,neg_zero]
      have v := (Finset.sum_eq_zero_iff_of_nonneg (fun j hj => neg_nonneg.mpr (negD j hj))).mp e i hd
      exact (mul_eq_zero.mp (neg_eq_zero.mp v)).resolve_left (cd i hd).ne
    exact zm i hm

theorem interior_not_on_exterior {D M : Finset V} (dis : Disjoint D M)
    (c s : V → ℝ) (bal : ∑ i ∈ D ∪ M, c i*s i = 0)
    (cd : ∀ i∈D, c i<0) (cm : ∀ i∈M, 0<c i)
    (nonneg : ∀ i∈D∪M, 0≤s i) (exterior : ∃ i∈D∪M, s i≠0) :
    (¬ ∀ i∈D, s i=0) ∧ (¬ ∀ i∈M, s i=0) := by
  obtain ⟨i,hi,ne⟩ := exterior
  obtain ⟨d,m⟩ := circuit_slack_zero dis c s bal cd cm nonneg
  exact ⟨fun h => ne (d h i hi),fun h => ne (m h i hi)⟩

#print axioms interior_not_on_exterior
end KiwiLean.R420.Wall
