module

public import KiwiLean.R402.FixedFlagTransport
public import KiwiLean.R402.FixedBinaryAffineChart
public import KiwiLean.R402.FixedSurfaceChartCutBound

@[expose] public section

/-!
# R402 §5: the actual chosen flag admits the monic affine read

The rotated binary directions are U₁−cU₀ and U₀. Both lie in the
original affine plane and line gauges, so their true cut maxima follow
from the already selected flag. After changing binary coordinates and
monic normalizing, they read literally as 1 and t. The original
ambient and plane rings, and all their chosen rank spaces, are unchanged.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedFlagAffineRead

open MvPolynomial
open FixedFlagAvoidance FixedFlagCoordinates FixedFlagRankPlacement FixedFlagTransport
open FixedSurfaceCoordinateFlags FixedSurfaceHypersurfaceCut FixedSurfaceCutRanks
open FixedSurfaceCutMotion FixedSurfaceGenericRanks FixedSurfaceChartCutBound
open FixedBinaryAffineChart FixedSurfaceLineTrace GraphBinaryRestriction R401.ApolarTrace
open scoped Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-- The old horizontal forms becoming the new two binary variables. -/
def survivorForm (c : K) (i : Fin 2) : MvPolynomial AmbientVars K :=
  (![X (Sum.inl 1) - C c * X (Sum.inl 0), X (Sum.inl 0)] : Fin 2 → MvPolynomial AmbientVars K) i

theorem survivorForm_linear (c : K) (i : Fin 2) : (survivorForm c i).IsHomogeneous 1 := by
  fin_cases i
  · exact (isHomogeneous_X K (Sum.inl 1)).sub
      ((isHomogeneous_C AmbientVars c).mul (isHomogeneous_X K (Sum.inl 0)))
  · exact isHomogeneous_X K (Sum.inl 0)

theorem restrict_survivorForm (x : GrassmannianSquareZero.Chart → K) (c : K) (i : Fin 2) :
    changeBinary c (restrictToGraph x (survivorForm c i)) = X i := by
  fin_cases i
  · change changeBinary c (restrictToGraph x (X (Sum.inl 1) - C c * X (Sum.inl 0))) = X 0
    simp [restrictToGraph, graphVariable]
  · change changeBinary c (restrictToGraph x (X (Sum.inl 0))) = X 1
    simp [restrictToGraph, graphVariable]

def movedOuterDirection {b : ℕ} (P : H AmbientVars K b) (c : K) (i : Fin 2) : RingOf P :=
  hypersurfaceMk P (survivorForm c i)

def movedInnerDirection {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K) (c : K) (i : Fin 2) :
    CutAlgebra (firstElement P a) :=
  planeMk P a (movedOuterDirection P c i)

theorem movedOuterDegree {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K) (z : LineParameters K)
    (nonzero : (binaryEquation (flagEquation a z P)).val ≠ 0) (c : K) (i : Fin 2) (d : ℤ)
    (v : RingOf P) (h : v ∈ (originalFirstCut P a z nonzero).grade d) :
    movedOuterDirection P c i * v ∈ (originalFirstCut P a z nonzero).grade (d + 1) := by
  rw [originalFirstCut_grade] at h ⊢
  exact linear_mul_hypersurfaceGrade P ⟨_, survivorForm_linear c i⟩ d v h

theorem movedInnerDegree {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K) (z : LineParameters K)
    (nonzero : (binaryEquation (flagEquation a z P)).val ≠ 0) (c : K) (i : Fin 2) (d : ℤ)
    (v : CutAlgebra (firstElement P a)) (h : v ∈ (originalSecondCut P a z nonzero).grade d) :
    movedInnerDirection P a c i * v ∈ (originalSecondCut P a z nonzero).grade (d + 1) := by
  rw [originalSecondCut_grade] at h ⊢
  obtain ⟨u, hu, rfl⟩ := h
  change movedInnerDirection P a c i * planeMk P a u ∈ _
  refine ⟨movedOuterDirection P c i * u, ?_, map_mul (planeMk P a) _ _⟩
  exact linear_mul_hypersurfaceGrade P ⟨_, survivorForm_linear c i⟩ d u hu

/-- Explicit plane candidate realizing any one of the two rotated directions. -/
theorem firstElement_moved_direction {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K)
    (c : K) (i : Fin 2) (s : K) :
    ∃ a' : PlaneParameters K, firstElement P a' = firstElement P a + s • movedOuterDirection P c i := by
  fin_cases i
  · refine ⟨(a - s • Pi.single (planeLeft 1) 1) - (-(s * c)) • Pi.single (planeLeft 0) 1, ?_⟩
    rw [firstElement_horizontal, firstElement_horizontal]
    change _ = firstElement P a + s • hypersurfaceMk P (X (Sum.inl 1) - C c * X (Sum.inl 0))
    have rename : C c * X (Sum.inl 0) = c • (X (Sum.inl 0) : MvPolynomial AmbientVars K) := by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [rename, map_sub, map_smul, smul_sub, smul_smul, neg_smul, sub_eq_add_neg, add_assoc]
  · exact ⟨a - s • Pi.single (planeLeft 0) 1, firstElement_horizontal P a 0 s⟩

theorem secondElement_moved_direction {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K)
    (z : LineParameters K) (c : K) (i : Fin 2) (s : K) :
    ∃ z' : LineParameters K, secondElement P a z' = secondElement P a z + s • movedInnerDirection P a c i := by
  fin_cases i
  · refine ⟨(z - s • Pi.single 1 1) - (-(s * c)) • Pi.single 0 1, ?_⟩
    rw [secondElement_horizontal, secondElement_horizontal]
    change _ = secondElement P a z +
      s • planeMk P a (hypersurfaceMk P (X (Sum.inl 1) - C c * X (Sum.inl 0)))
    have rename : C c * X (Sum.inl 0) = c • (X (Sum.inl 0) : MvPolynomial AmbientVars K) := by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [rename, map_sub, map_smul, map_sub, map_smul, smul_sub, smul_smul, neg_smul, sub_eq_add_neg, add_assoc]
  · exact ⟨z - s • Pi.single 0 1, secondElement_horizontal P a z 0 s⟩

theorem first_moved_maximum {b : ℕ} (P : H AmbientVars K b) (T : ℕ → Submodule K (RingOf P))
    (a : PlaneParameters K) (z : LineParameters K) (nonzero : (binaryEquation (flagEquation a z P)).val ≠ 0)
    (l j : ℕ) (maximal : a ∈ RankMaximum (planeFamily P T l j)) (c : K) (i : Fin 2) (s : K) :
    Module.finrank K (cutFamily (originalFirstCut P a z nonzero) (T l) l j (movedOuterDirection P c i) s).range ≤
      Module.finrank K (cutFamily (originalFirstCut P a z nonzero) (T l) l j (movedOuterDirection P c i) 0).range := by
  obtain ⟨a', direction⟩ := firstElement_moved_direction P a c i s
  have compare := maximal a'
  rw [planeFamily, planeFamily, direction] at compare
  have base : firstElement P a + (0 : K) • movedOuterDirection P c i = firstElement P a := by
    rw [zero_smul, add_zero]
  change Module.finrank K (powerMap ((originalFirstCut P a z nonzero).grade ((l : ℤ) - j))
      (T l) j (firstElement P a + s • movedOuterDirection P c i)).range ≤
    Module.finrank K (powerMap ((originalFirstCut P a z nonzero).grade ((l : ℤ) - j))
      (T l) j (firstElement P a + (0 : K) • movedOuterDirection P c i)).range
  rw [originalFirstCut_grade, base]
  exact compare

theorem second_moved_maximum {b : ℕ} (P : H AmbientVars K b) (T : ℕ → Submodule K (RingOf P))
    (a : PlaneParameters K) (z : LineParameters K) (nonzero : (binaryEquation (flagEquation a z P)).val ≠ 0)
    (l j i : ℕ) (maximal : z ∈ RankMaximum (lineFamily P T a l j i)) (c : K) (dir : Fin 2) (s : K) :
    Module.finrank K (cutFamily (originalSecondCut P a z nonzero)
      (cutImage (originalFirstCut P a z nonzero) (T l) l j) (l - j) i (movedInnerDirection P a c dir) s).range ≤
    Module.finrank K (cutFamily (originalSecondCut P a z nonzero)
      (cutImage (originalFirstCut P a z nonzero) (T l) l j) (l - j) i (movedInnerDirection P a c dir) 0).range := by
  obtain ⟨z', direction⟩ := secondElement_moved_direction P a z c dir s
  have compare := maximal z'
  rw [lineFamily, lineFamily, direction, preselectedCutImage_eq P a _ (originalFirstCut_grade P a z nonzero)] at compare
  let L := cutImage (originalFirstCut P a z nonzero) (T l) l j
  have base : secondElement P a z + (0 : K) • movedInnerDirection P a c dir = secondElement P a z := by
    rw [zero_smul, add_zero]
  change Module.finrank K (powerMap ((originalSecondCut P a z nonzero).grade (((l - j : ℕ) : ℤ) - i))
      L i (secondElement P a z + s • movedInnerDirection P a c dir)).range ≤
    Module.finrank K (powerMap ((originalSecondCut P a z nonzero).grade (((l - j : ℕ) : ℤ) - i))
      L i (secondElement P a z + (0 : K) • movedInnerDirection P a c dir)).range
  rw [originalSecondCut_grade, base]
  exact compare

abbrev oldBinary {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K) (z : LineParameters K) :
    H (Fin 2) K b := binaryEquation (flagEquation a z P)

abbrev normalizedFlagBinary {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K) (z : LineParameters K)
    (c : K) : H (Fin 2) K b := monicBinary (changeBinaryDegree c b (oldBinary P a z))

def affineFlagEquiv {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K) (z : LineParameters K)
    (c : K) (lc : (dehom ((changeBinaryDegree c b) (oldBinary P a z)).val).leadingCoeff ≠ 0) :
    CutAlgebra (secondElement P a z) ≃ₐ[K] BinaryQuotient (normalizedFlagBinary P a z c) :=
  (binaryFlagEquiv P a z).trans (monicBinaryEquiv (oldBinary P a z) c lc)

/-- Exact map of any original representative through both real cuts and the new chart. -/
theorem affineFlagEquiv_read {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K) (z : LineParameters K)
    (c : K) (lc : (dehom ((changeBinaryDegree c b) (oldBinary P a z)).val).leadingCoeff ≠ 0)
    (F : MvPolynomial AmbientVars K) :
    affineFlagEquiv P a z c lc (cutMk (K := K) (secondElement P a z) (planeMk P a (hypersurfaceMk P F))) =
      binaryMk (normalizedFlagBinary P a z c) (changeBinary c (restrictToGraph (flagPoint a z) F)) := by
  change monicBinaryEquiv (oldBinary P a z) c lc (binaryFlagEquiv P a z
    ((Ideal.Quotient.mkₐ K (Ideal.span {secondElement P a z})) (planeMk P a (hypersurfaceMk P F)))) = _
  rw [binaryFlagEquiv_read]
  rfl

theorem affineFlagEquiv_graded {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K) (z : LineParameters K)
    (c : K) (lc : (dehom ((changeBinaryDegree c b) (oldBinary P a z)).val).leadingCoeff ≠ 0)
    (nonzero : (oldBinary P a z).val ≠ 0) (d : ℤ) (v : CutAlgebra (firstElement P a))
    (h : v ∈ (originalSecondCut P a z nonzero).grade d) :
    affineFlagEquiv P a z c lc (cutMk (K := K) (secondElement P a z) v) ∈
      binaryGrade (normalizedFlagBinary P a z c) d.toNat := by
  have graded := binaryFlagEquiv_preserves_grade P a z nonzero d v h
  change monicBinaryEquiv (oldBinary P a z) c lc (binaryFlagEquiv P a z
    ((Ideal.Quotient.mkₐ K (Ideal.span {secondElement P a z})) v)) ∈ _
  by_cases neg : d < 0
  · rw [hypersurfaceGrade_negative _ _ neg] at graded
    rw [(Submodule.mem_bot K).mp graded, map_zero]
    exact Submodule.zero_mem _
  · rw [hypersurfaceGrade_nonnegative _ _ (Int.not_lt.mp neg)] at graded
    obtain ⟨F, hF, same⟩ := graded
    refine ⟨changeBinary c F, changeBinary_grade c hF, ?_⟩
    rw [← same]
    rfl

theorem affineFlag_read_direction {b : ℕ} (P : H AmbientVars K b) (a : PlaneParameters K) (z : LineParameters K)
    (c : K) (lc : (dehom ((changeBinaryDegree c b) (oldBinary P a z)).val).leadingCoeff ≠ 0)
    (i : Fin 2) (p : K[X]) (normalized : dehom (normalizedFlagBinary P a z c).val = p) :
    binaryAffineRead (normalizedFlagBinary P a z c) p normalized
      (affineFlagEquiv P a z c lc (cutMk (K := K) (secondElement P a z) (movedInnerDirection P a c i))) =
      (![1, AdjoinRoot.root p] : Fin 2 → AdjoinRoot p) i := by
  rw [movedInnerDirection, movedOuterDirection, affineFlagEquiv_read, restrict_survivorForm, binaryAffineRead_mk]
  fin_cases i <;> simp [lineRead, dehom]

end

end KiwiLean.R402.FixedFlagAffineRead
