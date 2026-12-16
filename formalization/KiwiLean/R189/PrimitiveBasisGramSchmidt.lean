import KiwiLean.R189.PrimitiveCovolumeProduct
import KiwiLean.R189.PeelGramSchmidt
import KiwiLean.R189.MatchedBasisGramSchmidt

/-!
# R189: Gram–Schmidt concatenation along an arbitrary primitive plane

A basis of the saturated kernel and lifts of a quotient basis splice
to an integer basis. The lengths of this entire basis are the ordered
kernel list followed by the ordered intrinsic quotient list. This is
geometric: earlier columns span the kernel, and a later column can be
replaced by its perpendicular projection modulo their span.
-/

noncomputable section

open Set Module InnerProductSpace
open scoped InnerProductSpace
open KiwiLean.R189.StableMinima KiwiLean.R189.PrimitiveProjection
open KiwiLean.R189.PrimitiveCovolumeProduct KiwiLean.R189.PeelGramSchmidt
open KiwiLean.R189.MatchedBasisGramSchmidt

namespace KiwiLean.R189.PrimitiveBasisGramSchmidt

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Extending the index range and embedding the initial block
isometrically does not change its Gram–Schmidt residuals. -/
theorem gramSchmidt_castAdd_embedded {r s : ℕ} (f : Fin (r + s) → E)
    (W : Submodule ℝ E) (g : Fin r → W)
    (head : ∀ i, f (Fin.castAdd s i) = (g i : E)) (i : Fin r) :
    gramSchmidt ℝ f (Fin.castAdd s i) = ((gramSchmidt ℝ g i : W) : E) := by
  let a := gramSchmidt ℝ g i
  have mapped : (prefixSpan g i).map W.subtype ≤ prefixSpan f (Fin.castAdd s i) := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change (g j : E) ∈ prefixSpan f (Fin.castAdd s i)
    rw [← head j]
    exact mem_prefixSpan f (show Fin.castAdd s j < Fin.castAdd s i from hj)
  apply gramSchmidt_eq_of_prefix f (Fin.castAdd s i) (a : E)
  · rw [head]
    exact mapped (Submodule.mem_map_of_mem (sub_gramSchmidt_mem_prefix g i))
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro k before
      rw [head, ← Submodule.coe_inner]
      exact gramSchmidt_inv_triangular ℝ g (show k < i from before)
    · intro k before
      change r + k.val < i.val at before
      omega

variable [FiniteDimensional ℝ E]

/-- Once the initial block spans W, each tail residual is precisely the
embedded Gram–Schmidt residual of the projected tail. -/
theorem gramSchmidt_natAdd_projected {r s : ℕ} (f : Fin (r + s) → E)
    (W : Submodule ℝ E) (g : Fin r → W) (h : Fin s → Wᗮ)
    (head : ∀ i, f (Fin.castAdd s i) = (g i : E))
    (fullSpan : Submodule.span ℝ (Set.range g) = ⊤)
    (tail : ∀ j, Wᗮ.orthogonalProjectionOnto (f (Fin.natAdd r j)) = h j) (i : Fin s) :
    gramSchmidt ℝ f (Fin.natAdd r i) = ((gramSchmidt ℝ h i : Wᗮ) : E) := by
  let a := gramSchmidt ℝ h i
  let earlier := prefixSpan f (Fin.natAdd r i)
  have wholeHead : W ≤ earlier := by
    have mappedSpan : (Submodule.span ℝ (Set.range g)).map W.subtype = W := by
      rw [fullSpan, Submodule.map_top, Submodule.range_subtype]
    rw [← mappedSpan, Submodule.map_span, ← Set.range_comp]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change (g j : E) ∈ earlier
    rw [← head j]
    apply mem_prefixSpan f
    change j.val < r + i.val
    omega
  have normalDifference (j : Fin s) : f (Fin.natAdd r j) - (h j : E) ∈ W := by
    rw [← tail j]
    have perpendicular := (Wᗮ : Submodule ℝ E).sub_starProjection_mem_orthogonal (f (Fin.natAdd r j))
    rw [Submodule.orthogonal_orthogonal] at perpendicular
    exact perpendicular
  have tailSpan : (prefixSpan h i).map (Wᗮ : Submodule ℝ E).subtype ≤ earlier := by
    rw [Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    have fIn : f (Fin.natAdd r j) ∈ earlier :=
      mem_prefixSpan f ((Fin.natAdd_lt_natAdd_iff r).mpr hj)
    have both := Submodule.sub_mem earlier fIn (wholeHead (normalDifference j))
    change (h j : E) ∈ earlier
    rwa [sub_sub_cancel] at both
  apply gramSchmidt_eq_of_prefix f (Fin.natAdd r i) (a : E)
  · have tailDiff : (h i : E) - (a : E) ∈ earlier :=
      tailSpan (Submodule.mem_map_of_mem (sub_gramSchmidt_mem_prefix h i))
    have both := Submodule.add_mem earlier (wholeHead (normalDifference i)) tailDiff
    convert both using 1
    abel
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro k _
      rw [head, real_inner_comm]
      exact (Submodule.mem_orthogonal W _).mp a.2 (g k) (g k).2
    · intro k before
      rw [← (Wᗮ : Submodule ℝ E).inner_orthogonalProjectionOnto_eq_of_mem_left a (f (Fin.natAdd r k)),
        tail k]
      exact gramSchmidt_inv_triangular ℝ h ((Fin.natAdd_lt_natAdd_iff r).mp before)

/-- The Gram–Schmidt length list of an actual spliced integer lattice
basis is the concatenation of the two intrinsic lists, in that order. -/
theorem exists_basis_primitive_concat_lengths (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (P : PrimitivePlane L) {r s : ℕ}
    (a : Basis (Fin r) ℤ (latticeIn L P.1))
    (b : Basis (Fin s) ℤ (quotientLattice L P)) :
    ∃ c : Basis (Fin (r + s)) ℤ L,
      (∀ i, gsLength c (Fin.castAdd s i) = gsLength a i) ∧
      ∀ j, gsLength c (Fin.natAdd r j) = gsLength b j := by
  obtain ⟨d, left, right⟩ := exists_adapted_primitive_basis L P a b
  let c := d.reindex finSumFinEquiv
  let W := P.1
  let f : Fin (r + s) → E := fun i => c i
  let g : Fin r → W := fun i => a i
  let h : Fin s → Wᗮ := fun i => b i
  have head (i : Fin r) : f (Fin.castAdd s i) = (g i : E) := by
    change ((c (Fin.castAdd s i) : L) : E) = _
    rw [show c (Fin.castAdd s i) = d (Sum.inl i) by
      rw [Basis.reindex_apply, finSumFinEquiv_symm_apply_castAdd], left]
    rfl
  have tail (j : Fin s) : Wᗮ.orthogonalProjectionOnto (f (Fin.natAdd r j)) = h j := by
    change quotientProjection P (c (Fin.natAdd r j) : E) = (b j : Wᗮ)
    rw [show c (Fin.natAdd r j) = d (Sum.inr j) by
      rw [Basis.reindex_apply, finSumFinEquiv_symm_apply_natAdd]]
    exact congrArg (fun x : quotientLattice L P => (x : Wᗮ)) (right j)
  have fullSpan : Submodule.span ℝ (Set.range g) = ⊤ := by
    let realBasis := a.ofZLatticeBasis ℝ (latticeIn L W)
    have realCoe : (realBasis : Fin r → W) = g := funext (a.ofZLatticeBasis_apply ℝ (latticeIn L W))
    simpa only [realCoe] using realBasis.span_eq
  refine ⟨c, ?_, ?_⟩
  · intro i
    change ‖gramSchmidt ℝ f (Fin.castAdd s i)‖ = ‖gramSchmidt ℝ g i‖
    rw [gramSchmidt_castAdd_embedded f W g head, Submodule.norm_coe]
  · intro j
    change ‖gramSchmidt ℝ f (Fin.natAdd r j)‖ = ‖gramSchmidt ℝ h j‖
    rw [gramSchmidt_natAdd_projected f W g h head fullSpan tail, Submodule.norm_coe]

end KiwiLean.R189.PrimitiveBasisGramSchmidt
