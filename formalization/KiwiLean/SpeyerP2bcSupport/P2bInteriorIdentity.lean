module

public import KiwiLean.SpeyerP2bcSupport.P2bArrangement
public import KiwiLean.SpeyerP2bcSupport.P2bDimValuation

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Set
open scoped Topology BigOperators Classical
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Refining each open cell by the same arrangement proves the signed
closed-indicator identity. Empty sign chambers contribute zero. -/
theorem signed_closed_of_chamber_partition {I : Type*} [Fintype I] (L : List (HyperCut V))
    (S : Set V) (Q : I→Set V) (hs : Convex ℝ S) (hc : IsClosed S)
    (hQ : ∀ i,Convex ℝ (Q i)) (cQ : ∀ i,IsClosed (Q i))
    (hsub : ∀ i, intrinsicInterior ℝ (Q i) ⊆ intrinsicInterior ℝ S)
    (hcover : ∀ p : Pattern L.length,
      (intrinsicInterior ℝ S ∩ patternRegion L p).Nonempty →
        ∃ i, intrinsicInterior ℝ S ∩ patternRegion L p =
          intrinsicInterior ℝ (Q i) ∩ patternRegion L p)
    (hdisj : Pairwise (fun i j=>Disjoint (intrinsicInterior ℝ (Q i)) (intrinsicInterior ℝ (Q j))))
    (x : V) :
    signedClosed S x=∑ i,signedClosed (Q i) x := by
  classical
  rw [signed_arrangement L S hs hc x]
  simp_rw [fun i=>signed_arrangement L (Q i) (hQ i) (cQ i) x]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  let A := intrinsicInterior ℝ S ∩ patternRegion L p
  let B (i : I) := intrinsicInterior ℝ (Q i) ∩ patternRegion L p
  change signedOpenClosure A x=∑ i,signedOpenClosure (B i) x
  have H (i : I) : B i⊆A := inter_subset_inter (hsub i) subset_rfl
  by_cases hn : A.Nonempty
  · obtain ⟨i,eq⟩ := hcover p hn
    change A=B i at eq
    rw [Finset.sum_eq_single i,eq]
    · intro j _ hj
      have e : B j=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro z hz
        have hi : z∈B i := eq ▸ H j hz
        exact (Set.disjoint_left.mp (hdisj (Ne.symm hj))) hi.1 hz.1
      simp [signedOpenClosure,e,indicator]
    · simp
  · have e := Set.not_nonempty_iff_eq_empty.mp hn
    have eB (i : I) : B i=∅ := Set.eq_empty_of_subset_empty (e ▸ H i)
    simp [e,eB,signedOpenClosure,indicator]

theorem signed_indicator_of_chamber_partition {I : Type*} [Fintype I] (L : List (HyperCut V))
    (S : Set V) (Q : I→Set V) (hs : Convex ℝ S) (hc : IsClosed S)
    (hQ : ∀ i,Convex ℝ (Q i)) (cQ : ∀ i,IsClosed (Q i))
    (hsub : ∀ i, intrinsicInterior ℝ (Q i) ⊆ intrinsicInterior ℝ S)
    (hcover : ∀ p : Pattern L.length,
      (intrinsicInterior ℝ S ∩ patternRegion L p).Nonempty →
        ∃ i, intrinsicInterior ℝ S ∩ patternRegion L p =
          intrinsicInterior ℝ (Q i) ∩ patternRegion L p)
    (hdisj : Pairwise (fun i j=>Disjoint (intrinsicInterior ℝ (Q i)) (intrinsicInterior ℝ (Q j))))
    (x : V) :
    indicator S x=∑ i,(-1:ℚ)^(polyDim S+polyDim (Q i))*indicator (Q i) x := by
  have H := congrArg (fun y : ℚ=>(-1:ℚ)^(polyDim S)*y)
    (signed_closed_of_chamber_partition L S Q hs hc hQ cQ hsub hcover hdisj x)
  simp only [signedClosed,Finset.mul_sum,←mul_assoc,←pow_add] at H
  have e : (-1:ℚ)^(polyDim S+polyDim S)=1 := by rw [←two_mul,pow_mul]; norm_num
  simpa only [e,one_mul] using H

omit [FiniteDimensional ℝ V] in
theorem chamber_partition_cover_of_constant_membership {I : Type*}
    (L : List (HyperCut V)) (S : Set V) (Q : I→Set V)
    (hsub : ∀ i, intrinsicInterior ℝ (Q i) ⊆ intrinsicInterior ℝ S)
    (hc : ∀ x∈intrinsicInterior ℝ S, ∃ i,x∈intrinsicInterior ℝ (Q i))
    (hf : ∀ (p : Pattern L.length) i {x y : V},
      x∈intrinsicInterior ℝ S → y∈intrinsicInterior ℝ S →
      x∈patternRegion L p → y∈patternRegion L p →
      x∈intrinsicInterior ℝ (Q i) → y∈intrinsicInterior ℝ (Q i)) :
    ∀ p : Pattern L.length,
      (intrinsicInterior ℝ S ∩ patternRegion L p).Nonempty →
        ∃ i, intrinsicInterior ℝ S ∩ patternRegion L p =
          intrinsicInterior ℝ (Q i) ∩ patternRegion L p := by
  rintro p ⟨x,hx,hxp⟩
  obtain ⟨i,hi⟩ := hc x hx
  refine ⟨i,subset_antisymm ?_ (inter_subset_inter (hsub i) subset_rfl)⟩
  rintro y ⟨hy,hyp⟩
  exact ⟨hf p i hx hy hxp hyp hi,hyp⟩

#print axioms chamber_partition_cover_of_constant_membership
#print axioms signed_indicator_of_chamber_partition
end KiwiLean.Speyer.Structure.Penultimate
