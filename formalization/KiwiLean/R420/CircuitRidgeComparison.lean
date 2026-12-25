module

public import KiwiLean.R420.CircuitAnchoredCancellation

/-! # Transporting a trace normalization across unchanged ridges

Two compatible face-ring traces need agree on just one exterior facet,
not on every exterior facet. An interpolation row with value one at
the new vertex picks out the new facet; the old facet is already zero
in the trace difference. No determinant formula or comparison of
separately chosen interpolation rows is used.

The last theorem uses an exterior ridge descent, e.g. decreasing a
generic functional on the dual from all common facets to its minimum.
-/
public section
noncomputable section
namespace KiwiLean.R420.Anchored
open MvPolynomial
set_option autoImplicit false

variable {V : Type*} [Fintype V] [DecidableEq V]
local notation "M" => MvPolynomial V ℝ

theorem ridge_step (L : M →ₗ[ℝ] ℝ) (r : Finset V) {i j : V} (jr : j ∉ r)
    (h : V → ℝ) (hr : ∀ t ∈ r, h t = 0) (hj : h j = 1)
    (row : L (linear h * product r) = 0)
    (old : L (product (insert i r)) = 0)
    (dead : ∀ u ∉ r, u ≠ i → u ≠ j → L (product (insert u r)) = 0) :
    L (product (insert j r))=0 := by
  classical
  rw [linear,Finset.sum_mul,map_sum,Finset.sum_eq_single j] at row
  · rw [smul_mul_assoc,map_smul,hj,one_smul] at row
    simpa only [product,Finset.prod_insert jr] using row
  · intro u _ uj
    rw [smul_mul_assoc,map_smul]
    by_cases ur : u ∈ r
    · rw [hr u ur,zero_smul]
    have z : L (product (insert u r)) = 0 := by
      by_cases ui : u=i
      · simpa only [ui] using old
      exact dead u ur ui uj
    rw [product,Finset.prod_insert ur] at z
    change L (X u * product r)=0 at z
    rw [z,smul_zero]
  simp

/-- All live extensions of the shared ridge are the indicated two
facets. The predicate `live` can be the union of both triangulations. -/
@[expose] def RidgeNeighbor (live : Finset V → Prop) (F G : Finset V) : Prop :=
  ∃ (r : Finset V) (i j : V), j ∉ r ∧ F=insert i r ∧ G=insert j r ∧
    live G ∧ ∀ u ∉ r, live (insert u r) → u=i ∨ u=j

theorem ridge_transport (L : M →ₗ[ℝ] ℝ) {live : Finset V → Prop}
    (dead : ∀ s, ¬live s → L (product s) = 0)
    (elim : ∀ s, live s → ∀ v ∈ s, ∃ h : V → ℝ,
      (∀ j ∈ s, h j = if j=v then 1 else 0) ∧ ∀ p : M, L (linear h*p)=0)
    {F G : Finset V} (step : RidgeNeighbor live F G) (old : L (product F)=0) :
    L (product G)=0 := by
  classical
  obtain ⟨r,i,j,jr,rfl,rfl,active,ext⟩ := step
  obtain ⟨h,hh,row⟩ := elim _ active j (Finset.mem_insert_self _ _)
  have f (t : V) (tr : t ∈ r) : h t=0 := by
    exact (hh t (Finset.mem_insert_of_mem tr)).trans
      (ite_eq_right (fun e : t = j => jr (e ▸ tr)))
  apply ridge_step L r jr h f ((hh j (Finset.mem_insert_self _ _)).trans (ite_eq_left rfl))
    (row _) old
  intro u ur ui uj
  exact dead _ fun hu => (ext u ur hu).elim ui uj

/-- Finite decreasing descent for the exterior dual graph: the omitted
maximal wall facet is never traversed, and the same normalization at the
chosen sink determines every exterior facet. -/
theorem exterior_of_descent {A : Type*} [Fintype A]
    (weight : A → ℝ) (sink : A) (P : A → Prop) (base : P sink)
    (descend : ∀ a ≠ sink, ∃ b, weight b < weight a ∧ (P b → P a)) :
    ∀ a, P a := by
  classical
  intro a
  by_contra ha
  let bad := Finset.univ.filter (fun a => ¬ P a)
  have bad_a : a ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩
  obtain ⟨m,hm,least⟩ := Finset.exists_min_image bad weight ⟨a,bad_a⟩
  have pm := (Finset.mem_filter.mp hm).2
  obtain ⟨b,lt,step⟩ := descend m (fun e => pm (e ▸ base))
  have bbad : b ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun pb => pm (step pb)⟩
  exact lt.not_ge (least b bbad)

#print axioms ridge_transport
#print axioms exterior_of_descent
end KiwiLean.R420.Anchored
