import KiwiLean.R189.PrimitiveSubplane
import KiwiLean.R189.MatchedZeroLayer
import KiwiLean.R189.StableExterior

/-!
# R189: actual primal and dual length floors in a minimum-slope factor

The least slope of a primitive factor gives a lower bound on the
covolume of each positive-rank primitive subplane. The one-dimensional
case bounds a nonzero primal point from below by α. For a primitive
dual point the zero slice has covolume det(P) times its length; the
subplane bound cancels α^(rank−1) and gives the floor 1/α. Rank one has
a zero-dimensional slice of covolume one.
-/

noncomputable section

open Set Module MeasureTheory
open scoped InnerProductSpace
open KiwiLean.R189.StableExterior KiwiLean.R189.StableMinima KiwiLean.R189.MinimumSlope
open KiwiLean.R189.PrimitiveSubplane KiwiLean.R189.PrimitiveBasis
open KiwiLean.R189.MatchedProjection KiwiLean.R189.IntrinsicProjection
open KiwiLean.R189.MatchedZeroLayer KiwiLean.R189.LatticeWindings KiwiLean.R189.GaussianMoment

namespace KiwiLean.R189.StableFactorFloors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- In the zero-dimensional intrinsic space the normalized
covolume is one: it is the norm of the empty wedge. -/
theorem primitiveCovolume_eq_one_of_rank_zero (L : Submodule ℤ E) [DiscreteTopology L]
    (P : PrimitivePlane L) (h : finrank ℝ P.1 = 0) : primitiveCovolume L P = 1 := by
  let S := P.1
  let M := latticeIn L S
  let b : Basis (Fin 0) ℤ M := Module.finBasisOfFinrankEq ℤ M ((ZLattice.rank ℝ M).trans h)
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  have covol := exterior_wedge_norm_eq_covolume S M b
  change ZLattice.covolume M volume = _
  rw [← covol]
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [← real_inner_self_eq_norm_sq, exteriorPower.inner_ιMulti_self, Matrix.det_isEmpty, one_pow]

/-- The real line through a nonzero lattice point is primitive and its
intrinsic covolume is at most the length of that point (equality only
requires the point to be a primitive generator). -/
theorem exists_primitive_rank_one_covolume_le_norm (L : Submodule ℤ E) [DiscreteTopology L]
    (v : L) (vNonzero : (v : E) ≠ 0) :
    ∃ Q : PrimitivePlane L, finrank ℝ Q.1 = 1 ∧ primitiveCovolume L Q ≤ ‖(v : E)‖ := by
  let S := ℝ ∙ (v : E)
  let M := latticeIn L S
  let z : S := ⟨v, Submodule.mem_span_singleton_self _⟩
  have zMem : z ∈ M := v.2
  have fullSpan : Submodule.span ℝ (M : Set S) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp x.2
    have coords : t • z = x := Subtype.ext ht
    exact coords ▸ Submodule.smul_mem _ _ (Submodule.subset_span zMem)
  let Q : PrimitivePlane L := ⟨S, fullSpan⟩
  let : IsZLattice ℝ M := ⟨fullSpan⟩
  have rankOne : finrank ℝ S = 1 := finrank_span_singleton vNonzero
  let b : Basis (Fin 1) ℤ M := Module.finBasisOfFinrankEq ℤ M ((ZLattice.rank ℝ M).trans rankOne)
  let y : M := ⟨z, zMem⟩
  let k : ℤ := b.repr y 0
  have yen : k • b 0 = y := by
    have coordinates := b.sum_repr y
    rw [Fin.sum_univ_one] at coordinates
    exact coordinates
  have multiply : (k : ℝ) • ((b 0 : S) : E) = (v : E) := by
    have equality := congrArg (fun p : M => ((p.1 : S) : E)) yen
    simpa only [Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ] using equality
  have kNonzero : k ≠ 0 := by
    intro zero
    rw [zero, Int.cast_zero, zero_smul] at multiply
    exact vNonzero multiply.symm
  have magnitude : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs kNonzero
  have basisNormLe : ‖((b 0 : S) : E)‖ ≤ ‖(v : E)‖ := by
    rw [← multiply, norm_smul, Real.norm_eq_abs]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right magnitude (norm_nonneg (((b 0 : S) : E)))
  let : MeasurableSpace S := borel S
  let : BorelSpace S := ⟨rfl⟩
  have covol := exterior_wedge_norm_eq_covolume S M b
  have wedgeNorm : ‖exteriorPower.ιMulti ℝ 1 (fun i => ((b i : S) : E))‖ = ‖((b 0 : S) : E)‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, exteriorPower.inner_ιMulti_self, Matrix.det_fin_one,
      Matrix.gram_apply, real_inner_self_eq_norm_sq]
  refine ⟨Q, rankOne, ?_⟩
  change ZLattice.covolume M volume ≤ _
  rw [← covol, wedgeNorm]
  exact basisNormLe

/-- The minimum slope already bounds the primal first minimum of the
selected intrinsic factor, without any lattice scaling yet. -/
theorem minimumSlope_primal_floor (L : Submodule ℤ E) [DiscreteTopology L]
    (P : PrimitivePlane L)
    (minimum : ∀ R : PrimitivePlane L, 0 < finrank ℝ R.1 →
      normalizedSlope L P ≤ normalizedSlope L R)
    (x : latticeIn L P.1) (nonzero : x ≠ 0) :
    normalizedSlope L P ≤ ‖(x : P.1)‖ := by
  have xNonzero : (x : P.1) ≠ 0 := fun zero => nonzero (Subtype.ext zero)
  obtain ⟨Q, rankOne, bound⟩ := exists_primitive_rank_one_covolume_le_norm (latticeIn L P.1) x xNonzero
  have stable := minimumSlope_pow_le_subplane_covolume L P Q
    (rankOne.symm ▸ Nat.one_pos) minimum
  rw [rankOne, pow_one] at stable
  exact stable.trans bound

/-- The exact intrinsic dual floor of the unscaled minimum-slope
factor. The zero-layer determinant accounts for the rank-one case
without a separate choice of normalized generator. -/
theorem minimumSlope_dual_floor (L : Submodule ℤ E) [DiscreteTopology L]
    (P : PrimitivePlane L) (pPositive : 0 < finrank ℝ P.1)
    (minimum : ∀ R : PrimitivePlane L, 0 < finrank ℝ R.1 →
      normalizedSlope L P ≤ normalizedSlope L R)
    (y : integralDual (latticeIn L P.1)) (nonzero : y ≠ 0) :
    (normalizedSlope L P)⁻¹ ≤ ‖(y : P.1)‖ := by
  let M := latticeIn L P.1
  let α := normalizedSlope L P
  have aPositive : 0 < α := Real.rpow_pos_of_pos (primitiveCovolume_pos L P) _
  let : DiscreteTopology (integralDual M) := integralDual_discrete M
  have yNonzero : (y : P.1) ≠ 0 := fun zero => nonzero (Subtype.ext zero)
  obtain ⟨w, k, wNonzero, primitive, kPositive, multiple⟩ :=
    exists_positive_primitive_generator y yNonzero
  let W := realNormalPlane (w : P.1)
  let : DiscreteTopology (intrinsicZeroLayer M (w : P.1)) := intrinsicZeroLayer_discrete M (w : P.1)
  let : IsZLattice ℝ (intrinsicZeroLayer M (w : P.1)) := intrinsicZeroLayer_isZLattice M w wNonzero
  let Q : PrimitivePlane M := ⟨W, IsZLattice.span_top (K := ℝ) (L := intrinsicZeroLayer M (w : P.1))⟩
  have rank : finrank ℝ Q.1 = finrank ℝ P.1 - 1 := realNormalPlane_finrank wNonzero
  have stable : α ^ finrank ℝ Q.1 ≤ primitiveCovolume M Q := by
    by_cases zeroRank : finrank ℝ Q.1 = 0
    · rw [zeroRank, pow_zero, primitiveCovolume_eq_one_of_rank_zero M Q zeroRank]
    · exact minimumSlope_pow_le_subplane_covolume L P Q (Nat.pos_of_ne_zero zeroRank) minimum
  have determinant : primitiveCovolume M Q = primitiveCovolume L P * ‖(w : P.1)‖ := by
    let : MeasurableSpace P.1 := borel P.1
    let : BorelSpace P.1 := ⟨rfl⟩
    exact intrinsicZeroLayer_covolume_eq_mul M wNonzero primitive
  have powerEq : α ^ finrank ℝ P.1 = α ^ (finrank ℝ P.1 - 1) * α := by
    rw [← pow_succ, show finrank ℝ P.1 - 1 + 1 = finrank ℝ P.1 by omega]
  rw [rank, determinant, ← normalizedSlope_pow_eq_covolume L P pPositive,
    show normalizedSlope L P = α from rfl, powerEq, mul_assoc] at stable
  have oneLe : 1 ≤ α * ‖(w : P.1)‖ := by
    apply le_of_mul_le_mul_left _ (pow_pos aPositive (finrank ℝ P.1 - 1))
    simpa only [mul_one] using stable
  have lower := (inv_le_iff_one_le_mul₀' aPositive).mpr oneLe
  have normMultiple : ‖(y : P.1)‖ = (k : ℝ) * ‖(w : P.1)‖ := by
    rw [multiple, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have kLe : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast kPositive
  rw [normMultiple]
  exact lower.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right kLe (norm_nonneg (w : P.1)))

end KiwiLean.R189.StableFactorFloors
