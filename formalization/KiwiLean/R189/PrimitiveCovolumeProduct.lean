import Mathlib.Analysis.InnerProductSpace.ProdL2
import KiwiLean.R189.PrimitiveProjection
import KiwiLean.R189.MatchedBasisSplice

/-!
# R189: exact covolume multiplication across an arbitrary primitive plane

The saturated kernel and genuine quotient give a split sequence of
free integer modules. In orthonormal frames of the kernel and its
perpendicular complement, the split integer basis has a block upper
triangular coordinate matrix. The product of its two absolute
diagonal determinants is the literal Euclidean covolume.
-/

noncomputable section

open Set Module MeasureTheory
open scoped Matrix InnerProductSpace
open KiwiLean.R189.StableMinima KiwiLean.R189.PrimitiveProjection
open KiwiLean.R189.MatchedBasisSplice

namespace KiwiLean.R189.PrimitiveCovolumeProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A basis of the primitive kernel followed by lifts of an arbitrary
basis of its genuine quotient gives a full integer basis. -/
theorem exists_adapted_primitive_basis (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (P : PrimitivePlane L) {r s : ℕ}
    (a : Basis (Fin r) ℤ (latticeIn L P.1))
    (b : Basis (Fin s) ℤ (quotientLattice L P)) :
    ∃ c : Basis (Fin r ⊕ Fin s) ℤ L,
      (∀ i, c (Sum.inl i) = includePrimitive L P (a i)) ∧
      ∀ j, projectLattice L P (c (Sum.inr j)) = b j := by
  obtain ⟨e, eHead, eQuot⟩ :=
    exists_linear_split_with_maps (includePrimitive L P) (projectLattice L P)
      (includePrimitive_injective L P) (projectLattice_surjective L P)
      (includePrimitive_range_eq_ker L P)
  let c := (a.prod b).map e
  refine ⟨c, ?_, ?_⟩
  · intro i
    have pairEq : (a.prod b) (Sum.inl i) = (a i, 0) :=
      Prod.ext (a.prod_apply_inl_fst b i) (a.prod_apply_inl_snd b i)
    change e ((a.prod b) (Sum.inl i)) = _
    rw [pairEq, eHead]
  · intro i
    have pairEq : (a.prod b) (Sum.inr i) = (0, b i) :=
      Prod.ext (a.prod_apply_inr_fst b i) (a.prod_apply_inr_snd b i)
    change projectLattice L P (e ((a.prod b) (Sum.inr i))) = _
    rw [pairEq, eQuot]

/-- A fixed orthonormal frame uses the normalized Euclidean Haar
measure, so no extra normalization factor enters its determinant. -/
private theorem covolume_eq_orthonormal_det {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Submodule ℤ F) [DiscreteTopology M] [IsZLattice ℝ M]
    (b : Basis ι ℤ M) (f : OrthonormalBasis ι ℝ F) :
    ZLattice.covolume M volume = |(Matrix.of fun i j => f.repr (b j : F) i).det| := by
  have frameVolume : volume.real (ZSpan.fundamentalDomain f.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped f.toBasis volume),
      measureReal_def]
    change (volume (parallelepiped f)).toReal = 1
    rw [f.volume_parallelepiped, ENNReal.toReal_one]
  rw [ZLattice.covolume_eq_det_mul_measureReal M volume b f.toBasis, frameVolume, mul_one,
    Basis.det_apply]
  rfl

/-- The intrinsic Euclidean covolume of the actual orthogonal quotient. -/
def quotientCovolume (L : Submodule ℤ E) (P : PrimitivePlane L) : ℝ :=
  let _ : MeasurableSpace P.1ᗮ := borel P.1ᗮ
  let _ : BorelSpace P.1ᗮ := ⟨rfl⟩
  ZLattice.covolume (quotientLattice L P) volume

/-- Determinants multiply across the actual saturated kernel and
orthogonal quotient, including the rank-zero cases. -/
theorem covolume_eq_primitive_mul_quotient [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] (P : PrimitivePlane L) :
    ZLattice.covolume L volume = primitiveCovolume L P * quotientCovolume L P := by
  classical
  let S := P.1
  let M := latticeIn L S
  let Q := quotientLattice L P
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  let : MeasurableSpace Sᗮ := borel Sᗮ
  let : BorelSpace Sᗮ := ⟨rfl⟩
  let r := finrank ℝ S
  let s := finrank ℝ Sᗮ
  let a : Basis (Fin r) ℤ M := Module.finBasisOfFinrankEq ℤ M (ZLattice.rank ℝ M)
  let b : Basis (Fin s) ℤ Q := Module.finBasisOfFinrankEq ℤ Q (ZLattice.rank ℝ Q)
  obtain ⟨c, head, tail⟩ := exists_adapted_primitive_basis L P a b
  let f := stdOrthonormalBasis ℝ S
  let g := stdOrthonormalBasis ℝ Sᗮ
  let frame := (f.prod g).map S.orthogonalDecomposition.symm
  let A : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => f.repr (a j : S) i
  let D : Matrix (Fin s) (Fin s) ℝ := Matrix.of fun i j => g.repr (b j : Sᗮ) i
  let X : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℝ :=
    Matrix.of fun i j => frame.repr (c j : E) i
  let B : Matrix (Fin r) (Fin s) ℝ := X.submatrix Sum.inl Sum.inr
  have frameLeft (i : Fin r) : frame (Sum.inl i) = (f i : E) := by
    simp [frame, OrthonormalBasis.prod_apply]
  have frameRight (i : Fin s) : frame (Sum.inr i) = (g i : E) := by
    simp [frame, OrthonormalBasis.prod_apply]
  have rightCoord (x : L) (i : Fin s) :
      frame.repr (x : E) (Sum.inr i) = g.repr (projectLattice L P x : Sᗮ) i := by
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, frameRight]
    exact ((Sᗮ : Submodule ℝ E).inner_orthogonalProjectionOnto_eq_of_mem_left (g i) (x : E)).symm
  have kernelKilled (x : M) : projectLattice L P (includePrimitive L P x) = 0 :=
    LinearMap.mem_ker.mp (includePrimitive_range_eq_ker L P ▸
      LinearMap.mem_range_self (includePrimitive L P) x)
  have Xblocks : X = Matrix.fromBlocks A B 0 D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j
    · change frame.repr (c (Sum.inl j) : E) (Sum.inl i) = f.repr (a j : S) i
      rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.repr_apply_apply, frameLeft, head]
      rfl
    · rfl
    · change frame.repr (c (Sum.inl j) : E) (Sum.inr i) = 0
      rw [rightCoord, head, kernelKilled]
      simp
    · change frame.repr (c (Sum.inr j) : E) (Sum.inr i) = g.repr (b j : Sᗮ) i
      rw [rightCoord, tail]
  change ZLattice.covolume L volume = ZLattice.covolume M volume * ZLattice.covolume Q volume
  rw [covolume_eq_orthonormal_det L c frame, covolume_eq_orthonormal_det M a f,
    covolume_eq_orthonormal_det Q b g]
  change |X.det| = |A.det| * |D.det|
  rw [Xblocks, Matrix.det_fromBlocks_zero₂₁, abs_mul]

end KiwiLean.R189.PrimitiveCovolumeProduct
