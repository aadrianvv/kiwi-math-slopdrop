import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import KiwiLean.R189.MatchedZeroLayer

/-!
# R189: the primal/dual cube bound in the bounded-rank stop

The orthonormal-coordinate cube with half-width r has Euclidean volume
(2r)^j and norm bound √j r. Apply the compact Minkowski theorem first at
r = (det L)^(1/j), then to the integral dual at the reciprocal radius.
A uniform positive lower bound on dual lengths therefore bounds the
first primal minimum by j divided by that floor.
-/

noncomputable section

open Set Module MeasureTheory
open scoped ENNReal
open KiwiLean.R189.MatchedProjection KiwiLean.R189.MatchedZeroLayer KiwiLean.R189.GaussianMoment

namespace KiwiLean.R189.CubeMinima

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The cube in an actual orthonormal frame satisfies the closed
Minkowski threshold at any half width whose jth power dominates
the covolume. -/
theorem exists_short_vector_of_covolume_le_radius_pow
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (rankPositive : 0 < finrank ℝ E) {r : ℝ} (radiusNonneg : 0 ≤ r)
    (volumeBound : ZLattice.covolume L volume ≤ r ^ finrank ℝ E) :
    ∃ x : L, x ≠ 0 ∧ ‖(x : E)‖ ≤ Real.sqrt (finrank ℝ E) * r := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos rankPositive
  let j := finrank ℝ E
  let b := stdOrthonormalBasis ℝ E
  let coords : E ≃L[ℝ] (Fin j → ℝ) :=
    b.repr.toContinuousLinearEquiv.trans (PiLp.continuousLinearEquiv 2 ℝ _)
  let lo : Fin j → ℝ := fun _ => -r
  let hi : Fin j → ℝ := fun _ => r
  let box : Set (Fin j → ℝ) := Set.Icc lo hi
  let cube : Set E := coords ⁻¹' box
  have coordVolume : MeasurePreserving coords volume volume :=
    (PiLp.volume_preserving_ofLp (Fin j)).comp b.measurePreserving_repr
  have cubeVolume : volume cube = ENNReal.ofReal ((2 * r) ^ j) := by
    calc
      _ = volume box := coordVolume.measure_preimage ((show MeasurableSet box from measurableSet_Icc).nullMeasurableSet)
      _ = (ENNReal.ofReal (r - -r)) ^ j := by
        simp only [box, Real.volume_Icc_pi, hi, lo, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = _ := by rw [← ENNReal.ofReal_pow (by linarith only [radiusNonneg]), sub_neg_eq_add, two_mul]
  have cubeSymmetric (x : E) (hx : x ∈ cube) : -x ∈ cube := by
    change lo ≤ coords x ∧ coords x ≤ hi at hx
    change lo ≤ coords (-x) ∧ coords (-x) ≤ hi
    rw [map_neg]
    constructor
    · intro i
      exact neg_le_neg (hx.2 i)
    · intro i
      exact neg_le.mp (hx.1 i)
  have cubeConvex : Convex ℝ cube :=
    (convex_Icc lo hi).linear_preimage coords.toLinearEquiv.toLinearMap
  have cubeCompact : IsCompact cube := by
    have setEq : cube = coords.symm '' box := by
      ext x
      exact ⟨fun hx => ⟨coords x, hx, coords.symm_apply_apply x⟩,
        fun ⟨y, hy, h⟩ => by simpa only [cube, Set.mem_preimage, ← h, coords.apply_symm_apply] using hy⟩
    rw [setEq]
    exact isCompact_Icc.image coords.symm.continuous
  let d := Free.chooseBasis ℤ L
  let fundamental := ZSpan.fundamentalDomain (d.ofZLatticeBasis ℝ)
  let : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
  let : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  have fund : IsAddFundamentalDomain L.toAddSubgroup fundamental volume :=
    ZLattice.isAddFundamentalDomain d volume
  have fundFinite : volume fundamental ≠ ⊤ :=
    ne_of_lt ((ZSpan.fundamentalDomain_isBounded _).measure_lt_top)
  have fundVolume : volume fundamental = ENNReal.ofReal (ZLattice.covolume L volume) := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume
      (ZLattice.isAddFundamentalDomain d volume)]
    exact (ENNReal.ofReal_toReal fundFinite).symm
  have minkowskiVolume : volume fundamental * 2 ^ finrank ℝ E ≤ volume cube := by
    change volume fundamental * 2 ^ j ≤ volume cube
    calc
      _ = ENNReal.ofReal (ZLattice.covolume L volume * 2 ^ j) := by
        rw [fundVolume, ENNReal.ofReal_mul (ZLattice.covolume_pos L volume).le,
          ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal (r ^ j * 2 ^ j) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right volumeBound (by positivity))
      _ = volume cube := by rw [cubeVolume, mul_comm (2 : ℝ) r, mul_pow]
  obtain ⟨x, xNonzero, xIn⟩ :=
    exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
      fund cubeSymmetric cubeConvex cubeCompact minkowskiVolume
  change lo ≤ coords x ∧ coords x ≤ hi at xIn
  refine ⟨x, xNonzero, ?_⟩
  have normSquare : ‖(x : E)‖ ^ 2 = ∑ i, (coords x i) ^ 2 := by
    rw [← b.repr.norm_map (x : E)]
    change ‖b.repr (x : E)‖ ^ 2 = ∑ i : Fin j, ((b.repr (x : E)).ofLp i) ^ 2
    simpa only [Real.norm_eq_abs, sq_abs] using
      PiLp.norm_sq_eq_of_L2 (fun _ : Fin j => ℝ) (b.repr (x : E))
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) radiusNonneg)).mp
  rw [normSquare]
  calc
    _ ≤ ∑ _ : Fin j, r ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [sq_abs] using
        (sq_le_sq₀ (abs_nonneg (coords x i)) radiusNonneg).mpr (abs_le.mpr ⟨xIn.1 i, xIn.2 i⟩)
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      change _ = (j : ℝ) * r ^ 2
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Put `r = (det L)^(1/j)`. The two genuine Minkowski witnesses
have bounds `√j r` and `√j/r`; the covolume identity uses the integral
dual of the same lattice, not any choice of Euclidean coordinate model. -/
theorem exists_primal_and_dual_short_vectors (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (rankPositive : 0 < finrank ℝ E) :
    ∃ x : L, x ≠ 0 ∧ ∃ y : integralDual L, y ≠ 0 ∧
      ‖(x : E)‖ * ‖(y : E)‖ ≤ (finrank ℝ E : ℝ) := by
  let := integralDual_discrete L
  let := integralDual_isZLattice L
  let j := finrank ℝ E
  let D := ZLattice.covolume L volume
  let r := D ^ (1 / (j : ℝ))
  have DPositive : 0 < D := ZLattice.covolume_pos L volume
  have rPositive : 0 < r := Real.rpow_pos_of_pos DPositive _
  have jNonzero : (j : ℝ) ≠ 0 := by exact_mod_cast rankPositive.ne'
  have powerEq : r ^ j = D := by
    dsimp only [r]
    rw [← Real.rpow_mul_natCast DPositive.le, one_div, inv_mul_cancel₀ jNonzero, Real.rpow_one]
  obtain ⟨x, xNonzero, xBound⟩ :=
    exists_short_vector_of_covolume_le_radius_pow L rankPositive rPositive.le (ge_of_eq powerEq)
  have dualPowerEq : r⁻¹ ^ j = ZLattice.covolume (integralDual L) volume := by
    rw [inv_pow, powerEq, integralDual_covolume_eq_inv]
  obtain ⟨y, yNonzero, yBound⟩ :=
    exists_short_vector_of_covolume_le_radius_pow (integralDual L) rankPositive
      (inv_nonneg.mpr rPositive.le) (ge_of_eq dualPowerEq)
  refine ⟨x, xNonzero, y, yNonzero, ?_⟩
  calc
    _ ≤ (Real.sqrt (j : ℝ) * r) * (Real.sqrt (j : ℝ) * r⁻¹) :=
      mul_le_mul xBound yBound (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) rPositive.le)
    _ = _ := by
      rw [mul_mul_mul_comm, mul_inv_cancel₀ rPositive.ne', mul_one, ← pow_two,
        Real.sq_sqrt (Nat.cast_nonneg _)]

/-- In particular, any positive floor on the *actual dual lattice*
bounds a nonzero primal vector above by j divided by the floor. -/
theorem exists_short_vector_of_dual_norm_lower (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (rankPositive : 0 < finrank ℝ E)
    {floor : ℝ} (positive : 0 < floor)
    (dualFloor : ∀ y : integralDual L, y ≠ 0 → floor ≤ ‖(y : E)‖) :
    ∃ x : L, x ≠ 0 ∧ ‖(x : E)‖ ≤ (finrank ℝ E : ℝ) / floor := by
  obtain ⟨x, xNonzero, y, yNonzero, product⟩ := exists_primal_and_dual_short_vectors L rankPositive
  exact ⟨x, xNonzero, (le_div_iff₀ positive).mpr
    ((mul_le_mul_of_nonneg_left (dualFloor y yNonzero) (norm_nonneg _)).trans product)⟩

end KiwiLean.R189.CubeMinima
