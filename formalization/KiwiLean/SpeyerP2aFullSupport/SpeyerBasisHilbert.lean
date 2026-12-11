module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerActualLeaf
public import KiwiLean.SpeyerP2aFullSupport.SpeyerOrientationSum
public import KiwiLean.SpeyerP2aFullSupport.SpeyerTangentGenerated

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Matroid
open scoped BigOperators Classical MonoidAlgebra
variable {n : ℕ} {K : Type*} [Field K]

theorem basisRays_zero {M : Matroid (Fin (n+1))} {B : Set (Fin (n+1))} (hB : M.IsBase B) :
    (0 : RealZeroSum n) ∈ basisRays M hB := by
  refine ⟨B,hB,?_⟩
  have H : basisDiff M hB hB = 0 := by
    apply Subtype.ext
    change bitVec B - bitVec B = 0
    exact sub_self _
  rw [H,map_zero]

theorem generated_basis_tangent {M : Matroid (Fin (n+1))} {B : Set (Fin (n+1))} (hB : M.IsBase B) :
    generatedCone (basisRays M hB) =
      tangentConvexCone (convexHull ℝ (basisRays M hB)) (convex_convexHull ℝ _) 0 := by
  have h := tangent_at_convexHull_generates (basisRays M hB) (basisRays_zero hB)
  rw [h]
  have hset : (fun u : RealZeroSum n => u - 0) '' basisRays M hB = basisRays M hB := by
    simp [sub_zero]
  rw [hset]
  unfold generatedCone
  rw [Set.insert_eq_of_mem (basisRays_zero hB)]

noncomputable def orderForBasis (φ : ℚ[RootLattice n] →+* K) (M : Matroid (Fin (n+1)))
    (B : Set (Fin (n+1))) (s : FinOrder (n+1)) : K :=
  if B = greedyPrefixSet M s (n+1) then orderedHilbert φ s else 0

theorem basisCone_witness (φ : ℚ[RootLattice n] →+* K)
    (hφ : ∀ i j : Fin (n+1), i ≠ j → φ (rootDifference (latticeRoot i j)) ≠ 0)
    (M : Matroid (Fin (n+1))) (hM : M.E = Set.univ) {B : Set (Fin (n+1))} (hB : M.IsBase B) :
    ∃ w : EvalWitness etaLattice φ (polarLattice (rootEmbed n) (generatedCone (basisRays M hB))),
      w.value = ∑ s, orderForBasis φ M B s := by
  have hreg (i : EdgeIndex n) (_ : i ∈ Finset.univ) : φ (rootDifference (edgeRoot i)) ≠ 0 :=
    hφ _ _ i.property.ne
  have hleaf (O : Finset (EdgeIndex n)) (_ : O ∈ (Finset.univ : Finset (EdgeIndex n)).powerset) :
      ∃ w : EvalWitness etaLattice φ
        (polarLattice (rootEmbed n) (generatedCone (signedRays (rootEmbed n) edgeRoot Finset.univ O ∪
          basisRays M hB))), w.value = orientationValue (orderForBasis φ M B) O := by
    rcases orientation_triangle_or_order O with ⟨i,j,k,hi,hj,hk⟩ | ⟨s,hs⟩
    · have hnot := cycle_not_orderOrientation hi hj hk
      rw [orientationValue,dite_eq_right hnot]
      exact cycle_leaf_zero φ hφ hB hi hj hk
    · obtain ⟨w,hw⟩ := order_leaf_value φ hφ hM hB s hs
      have hV : orientationValue (orderForBasis φ M B) O = orderForBasis φ M B s := by
        rw [orientation_eq_orderOrientation O s hs,orientationValue_order]
      exact ⟨w,hw.trans hV.symm⟩
  obtain ⟨w,hw⟩ := powerset_polar_cuts φ (rootEmbed n) edgeRoot Finset.univ (basisRays M hB)
    hreg (orientationValue (orderForBasis φ M B)) hleaf
  exact ⟨w,hw.trans (orientationValue_sum _)⟩

theorem basisTangent_witness (φ : ℚ[RootLattice n] →+* K)
    (hφ : ∀ i j : Fin (n+1), i ≠ j → φ (rootDifference (latticeRoot i j)) ≠ 0)
    (M : Matroid (Fin (n+1))) (hM : M.E = Set.univ) {B : Set (Fin (n+1))} (hB : M.IsBase B) :
    ∃ w : EvalWitness etaLattice φ (tangentLattice
        (fun x => rootEmbed n (Additive.ofMul x)) (convexHull ℝ (basisRays M hB)) 0),
      w.value = ∑ s, orderForBasis φ M B s := by
  obtain ⟨w,hw⟩ := basisCone_witness φ hφ M hM hB
  have he : polarLattice (rootEmbed n) (generatedCone (basisRays M hB)) =
      tangentLattice (fun x => rootEmbed n (Additive.ofMul x)) (convexHull ℝ (basisRays M hB)) 0 := by
    rw [generated_basis_tangent]
    rfl
  exact ⟨w.congr he,(EvalWitness.value_congr w he).trans hw⟩

noncomputable def basisHilbert (φ : ℚ[RootLattice n] →+* K)
    (hφ : ∀ i j : Fin (n+1), i ≠ j → φ (rootDifference (latticeRoot i j)) ≠ 0)
    (M : Matroid (Fin (n+1))) (hM : M.E = Set.univ) (B : Set (Fin (n+1))) : K :=
  if hB : M.IsBase B then (Classical.choose (basisTangent_witness φ hφ M hM hB)).value else 0

theorem basisHilbert_formula (φ : ℚ[RootLattice n] →+* K)
    (hφ : ∀ i j : Fin (n+1), i ≠ j → φ (rootDifference (latticeRoot i j)) ≠ 0)
    (M : Matroid (Fin (n+1))) (hM : M.E = Set.univ) {B : Set (Fin (n+1))} (hB : M.IsBase B) :
    basisHilbert φ hφ M hM B = ∑ s, orderForBasis φ M B s := by
  rw [basisHilbert,dite_eq_left hB]
  exact Classical.choose_spec (basisTangent_witness φ hφ M hM hB)

theorem weighted_basisHilbert_sum (φ : ℚ[RootLattice n] →+* K)
    (hφ : ∀ i j : Fin (n+1), i ≠ j → φ (rootDifference (latticeRoot i j)) ≠ 0)
    (M : Matroid (Fin (n+1))) (hM : M.E = Set.univ) (f : Set (Fin (n+1)) → K) :
    (∑ B ∈ Finset.univ.filter (fun B => M.IsBase B), basisHilbert φ hφ M hM B * f B) =
      ∑ s, orderedHilbert φ s * f (greedyPrefixSet M s (n+1)) := by
  classical
  let S : Finset (Set (Fin (n+1))) := Finset.univ.filter (fun B => M.IsBase B)
  have he : ∀ B∈S, basisHilbert φ hφ M hM B*f B = ∑ s, orderForBasis φ M B s*f B := by
    intro B hB
    rw [basisHilbert_formula φ hφ M hM (Finset.mem_filter.mp hB).2,Finset.sum_mul]
  change ∑ B∈S,_ = _
  rw [Finset.sum_congr rfl he,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  have hs : greedyPrefixSet M s (n+1) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,greedyFullBase M s hM⟩
  rw [Finset.sum_eq_single_of_mem _ hs]
  · simp [orderForBasis]
  · intro B _ hB
    simp [orderForBasis,hB]

#print axioms basisTangent_witness
#print axioms weighted_basisHilbert_sum
end KiwiLean.Speyer.Structure
