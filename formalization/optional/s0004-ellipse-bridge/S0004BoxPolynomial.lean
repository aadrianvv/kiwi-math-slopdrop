import S0004BoxAxis
import KiwiLean.S0004.SquareCoefficient
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! From the single-segment extrusion to the full rectangular extrusion
polynomial of a compact convex body. Only the exact projection/segment identity
from the attributed XTT dependency enters. -/
namespace KiwiLean.S0004
open Set MeasureTheory AFEquality MvPolynomial
open scoped Pointwise NNReal BigOperators
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The box formed by independently adding the indicated coordinate segments. -/
noncomputable def addBox (K : ConvexBody (ι → ℝ)) (r : ι → ℝ≥0) (A : Finset ι) : ConvexBody (ι → ℝ) :=
  K + ∑ i ∈ A, coordinateSegment i (r i)

/-- After any set of coordinate extrusions, the projected volume is the sum of
all subprojections times products of their erased side lengths. -/
theorem projectionMass_addBox (K : ConvexBody (ι → ℝ)) (r : ι → ℝ≥0) (A T : Finset ι) (hAT : A ⊆ T) :
    projectionMass (↑(addBox K r A)) T =
      ∑ D ∈ A.powerset, (∏ i ∈ D, (r i : ℝ)) * projectionMass (K : Set _) (T\D) := by
  induction A using Finset.induction_on generalizing T with
  | empty => simp [addBox]
  | @insert i A hi ih =>
    have hit := hAT (Finset.mem_insert_self i A)
    have hA := (Finset.insert_subset_iff.mp hAT).2
    have hAE : A ⊆ T.erase i := by
      intro j hj
      exact Finset.mem_erase.mpr ⟨fun h => hi (h ▸ hj),hA hj⟩
    have he : addBox K r (insert i A) = addBox K r A + coordinateSegment i (r i) := by
      simp only [addBox,Finset.sum_insert hi]; abel
    rw [he]
    have H := projectionMass_segment_insert (addBox K r A) (T.erase i) i (Finset.notMem_erase i T) (r i)
    rw [Finset.insert_erase hit] at H
    rw [H,ih T hA,ih _ hAE,Finset.sum_powerset_insert hi,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro D hD
    have hiD : i∉D := fun h => hi (Finset.mem_powerset.mp hD h)
    have Hdiff : T.erase i \ D = T \ insert i D := by
      ext j; simp only [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert]; tauto
    rw [Finset.prod_insert hiD,Hdiff,mul_assoc]

/-- Complete multivariate polynomial identity for the *actual* box-volume, in
all nonnegative side lengths and without interior/positive-volume assumptions. -/
theorem eval_volume_addBox (K : ConvexBody (ι → ℝ)) (r : ι → ℝ≥0) :
    eval (fun i => (r i : ℝ)) (projectedVolumePolynomial (projectionMass (K : Set _))) =
      volume.real (↑(addBox K r Finset.univ) : Set (ι → ℝ)) := by
  rw [← projectionMass_univ,projectionMass_addBox K r Finset.univ Finset.univ (fun _ h => h),
    eval_projectedVolumePolynomial,Finset.powerset_univ]
  let e : Equiv.Perm (Finset ι) := compl_involutive.toPerm _
  have he := Equiv.sum_comp e (fun D : Finset ι => (∏ i ∈ D, (r i:ℝ)) * projectionMass (K : Set _) Dᶜ)
  convert he using 1
  · apply Finset.sum_congr rfl
    intro S hS
    change _ = (∏ i ∈ Sᶜ, (r i:ℝ)) * projectionMass (K : Set _) Sᶜᶜ
    rw [compl_compl,mul_comm]

/-- The product polynomial represents the true product-body box volumes and
has exactly the complementary projection-volume coefficient. -/
theorem product_box_polynomial (K L : ConvexBody (ι → ℝ)) :
    ∃ p : MvPolynomial ι ℝ,
      (∀ r : ι → ℝ≥0, eval (fun i => (r i : ℝ)) p =
        volume.real ((↑(addBox K r Finset.univ) : Set (ι → ℝ)) ×ˢ (↑(addBox L r Finset.univ) : Set (ι → ℝ)))) ∧
      p.coeff (subsetExponent Finset.univ) =
        ∑ S : Finset ι, projectionMass (K:Set _) S * projectionMass (L:Set _) Sᶜ := by
  refine ⟨projectedVolumePolynomial (projectionMass (K:Set _)) *
    projectedVolumePolynomial (projectionMass (L:Set _)),?_,squarefree_coefficient_complementary ..⟩
  intro r
  rw [map_mul,eval_volume_addBox,eval_volume_addBox,Measure.volume_eq_prod,measureReal_prod_prod]

#print axioms product_box_polynomial
end KiwiLean.S0004
