module

public import KiwiLean.P1aSupport.P1aClones
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

open scoped BigOperators
namespace KiwiLean.P1a

theorem clone_ray_assignment {ι : Type*} [Fintype ι] (cap : ι → ℕ) (r p : ℕ)
    (h : ∑ i, cap i ≤ r*(p-1)) :
    Nonempty ((Σ i, Fin (cap i)) ↪ (Fin r × Fin (p-1))) := by
  apply Function.Embedding.nonempty_of_card_le
  simpa only [Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin] using h

noncomputable def cloneWeight {ι : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime]
    (cap count : ι → ℕ) : ZMod p :=
  ∏ i, ((cap i).descFactorial (count i) : ZMod p)⁻¹

/-- Deletion affects only its own column in the product of reciprocal
injection counts. The extension fiber supplies exactly the missing
factor, so all boundary terms are normalized consistently. -/
theorem whole_face_weight {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    (cap count : ι → ℕ) (i : ι) (hcap : cap i < p) (hcount : count i+1 ≤ cap i) :
    ((cap i-count i:ℕ):ZMod p) * cloneWeight cap (Function.update count i (count i+1)) =
      cloneWeight cap count := by
  unfold cloneWeight
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hh : (∏ j ∈ Finset.univ.erase i,
      ((cap j).descFactorial (Function.update count i (count i+1) j):ZMod p)⁻¹) =
      ∏ j ∈ Finset.univ.erase i, ((cap j).descFactorial (count j):ZMod p)⁻¹ := by
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hh,Function.update_self,mul_left_comm,normalized_face_coefficient hcap hcount]

#print axioms clone_ray_assignment
#print axioms whole_face_weight
end KiwiLean.P1a
