import Mathlib.Analysis.InnerProductSpace.ExteriorPower
import Mathlib.Algebra.Module.ZLattice.Covolume

/-!
# R189: the exterior vector of a lattice plane

In PROOF.md §4 the exterior vector of an integer lattice basis has three
roles: its norm is the intrinsic Euclidean covolume, its integer-minor
coordinates put it in one fixed discrete exterior lattice, and it
recovers the real span. Mathlib's canonical Euclidean exterior power
allows all three identifications without a separate row-chart API.
-/

noncomputable section

open Set Module MeasureTheory
open scoped RealInnerProductSpace Matrix

namespace KiwiLean.R189.StableExterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private theorem exteriorAlgebra_wedge_ne_zero_of_independent {r : ℕ} {f : Fin r → E}
    (independent : LinearIndependent ℝ f) : ExteriorAlgebra.ιMulti ℝ r f ≠ 0 := by
  intro zero
  have vanishes : exteriorPower.ιMulti ℝ r f = 0 := Subtype.ext zero
  have gramNonzero := (Matrix.det_gram_ne_zero_iff_linearIndependent (𝕜 := ℝ)).mpr independent
  apply gramNonzero
  rw [← exteriorPower.inner_ιMulti_self, vanishes, inner_zero_left]

/-- The nonzero exterior vector of an independent family determines
its actual span: wedging in a new vector is zero exactly on that span.
For the inclusion it is enough to wedge the individual vectors of the
other family, which give repeated factors. -/
theorem span_eq_of_exterior_wedge_eq {r : ℕ} {v w : Fin r → E}
    (vIndependent : LinearIndependent ℝ v) (wIndependent : LinearIndependent ℝ w)
    (same : exteriorPower.ιMulti ℝ r v = exteriorPower.ιMulti ℝ r w) :
    Submodule.span ℝ (Set.range v) = Submodule.span ℝ (Set.range w) := by
  have wedge_cons (x : E) (f : Fin r → E) :
      ExteriorAlgebra.ιMulti ℝ (r + 1) (Fin.cons x f) =
        ExteriorAlgebra.ι ℝ x * ExteriorAlgebra.ιMulti ℝ r f := by
    have tailEq : Matrix.vecTail (Fin.cons x f) = f := Fin.cons_comp_succ x f
    rw [ExteriorAlgebra.ιMulti_succ_apply, Fin.cons_zero, tailEq]
  have span_le_of_equal (f g : Fin r → E) (indep : LinearIndependent ℝ f)
      (same' : exteriorPower.ιMulti ℝ r f = exteriorPower.ιMulti ℝ r g) :
      Submodule.span ℝ (Set.range g) ≤ Submodule.span ℝ (Set.range f) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    by_contra outside
    have consIndependent : LinearIndependent ℝ (Fin.cons (g i) f) :=
      linearIndependent_finCons.mpr ⟨indep, outside⟩
    have gRepeat : ¬ Function.Injective (Fin.cons (g i) g) := by
      intro injective
      have sameIndices : (0 : Fin (r + 1)) = i.succ := injective (by simp)
      exact Fin.succ_ne_zero i sameIndices.symm
    have gZero :=
      (ExteriorAlgebra.ιMulti ℝ (r + 1)).map_eq_zero_of_not_injective _ gRepeat
    have sameAlgebra : ExteriorAlgebra.ιMulti ℝ r f = ExteriorAlgebra.ιMulti ℝ r g :=
      congrArg Subtype.val same'
    apply exteriorAlgebra_wedge_ne_zero_of_independent consIndependent
    rw [wedge_cons, sameAlgebra, ← wedge_cons]
    exact gZero
  exact le_antisymm (span_le_of_equal w v wIndependent same.symm)
    (span_le_of_equal v w vIndependent same)

/-- A lattice basis wedge in a subspace has the *intrinsic* covolume
as ambient exterior norm. The Gram matrix is computed in a genuine
orthonormal frame of the subspace. -/
theorem exterior_wedge_norm_eq_covolume (S : Submodule ℝ E)
    [MeasurableSpace S] [BorelSpace S]
    (M : Submodule ℤ S) [DiscreteTopology M] [IsZLattice ℝ M] {r : ℕ}
    (b : Basis (Fin r) ℤ M) :
    ‖exteriorPower.ιMulti ℝ r (fun i => ((b i : S) : E))‖ = ZLattice.covolume M volume := by
  have rankS : finrank ℝ S = r := by
    rw [← ZLattice.rank ℝ M, Module.finrank_eq_card_basis b, Fintype.card_fin]
  let e := (stdOrthonormalBasis ℝ S).reindex (finCongr rankS)
  let v : Fin r → S := fun i => b i
  let A : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i j => e.repr (v j) i
  have volumeOne : volume.real (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume),
      measureReal_def]
    change (volume (parallelepiped e)).toReal = 1
    rw [e.volume_parallelepiped, ENNReal.toReal_one]
  have covolumeEq : ZLattice.covolume M volume = |A.det| := by
    rw [ZLattice.covolume_eq_det_mul_measureReal M volume b e.toBasis, volumeOne, mul_one,
      Basis.det_apply]
    rfl
  have gramEq : Matrix.gram ℝ (fun i => ((b i : S) : E)) = Aᵀ * A := by
    change Matrix.gram ℝ v = Aᵀ * A
    rw [Matrix.gram_eq_conjTranspose_mul e v, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [covolumeEq]
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq, exteriorPower.inner_ιMulti_self, gramEq,
    Matrix.det_mul, Matrix.det_transpose, sq_abs, pow_two]

/-- Exterior coordinates with respect to an ambient integer lattice
basis are integer minors. We use the fixed exterior lattice generated
by the exterior powers of that real basis, not a bound on the lengths
of the individual columns of f. -/
theorem exterior_wedge_mem_integer_span (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {n r : ℕ}
    (B : Basis (Fin n) ℤ L) (f : Fin r → L) :
    exteriorPower.ιMulti ℝ r (fun i => (f i : E)) ∈
      Submodule.span ℤ (Set.range ((B.ofZLatticeBasis ℝ L).exteriorPower r)) := by
  apply (((B.ofZLatticeBasis ℝ L).exteriorPower r).mem_span_iff_repr_mem ℤ _).mpr
  intro s
  rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti]
  let rows := Set.powersetCard.ofFinEmbEquiv.symm s
  let A : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j => B.repr (f i) (rows j)
  refine ⟨A.det, ?_⟩
  change (A.det : ℝ) = _
  rw [Int.cast_det]
  congr 1
  ext i j
  exact (B.ofZLatticeBasis_repr_apply ℝ L (f i) (rows j)).symm

end KiwiLean.R189.StableExterior
