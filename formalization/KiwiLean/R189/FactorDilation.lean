import KiwiLean.R189.CoarseNormalizedFactor
import KiwiLean.R189.PeelGramSchmidt

/-!
# R189: normalize and restore the scale of an actual lattice factor

For positive α, the normalized lattice is the comap by x ↦ αx.
Its determinant is divided by α^rank; primal vectors scale by 1/α
and dual vectors by α. An actual normalized basis maps back to an
integer basis, with every Gram–Schmidt length multiplied by α.
-/

noncomputable section

open Set Module MeasureTheory InnerProductSpace
open scoped InnerProductSpace
open KiwiLean.R189.MatchedProjection KiwiLean.R189.PeelGramSchmidt
open KiwiLean.R189.MatchedBasisGramSchmidt KiwiLean.R189.MatchedRankInduction
open KiwiLean.R189.MatchedUniformEndpoints KiwiLean.R189.CoarseNormalizedFactor

namespace KiwiLean.R189.FactorDilation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Ambient multiplication by the positive restoring scale. -/
def dilation (α : ℝ) (positive : 0 < α) : E ≃L[ℝ] E :=
  (LinearEquiv.smulOfNeZero ℝ E α positive.ne').toContinuousLinearEquiv

theorem dilation_apply (α : ℝ) (positive : 0 < α) (x : E) :
    dilation α positive x = α • x := rfl

theorem dilation_symm_apply (α : ℝ) (positive : 0 < α) (x : E) :
    (dilation α positive).symm x = α⁻¹ • x := by
  apply (dilation α positive).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, dilation_apply, smul_smul,
    mul_inv_cancel₀ positive.ne', one_smul]

/-- Normalize the lattice by exactly 1/α, represented as an actual
linear comap, not a basis with rescaled formal lengths. -/
def normalizedLattice (M : Submodule ℤ E) (α : ℝ) (positive : 0 < α) : Submodule ℤ E :=
  ZLattice.comap ℝ M (dilation α positive).toLinearMap

instance normalizedLattice_discrete (M : Submodule ℤ E) [DiscreteTopology M]
    (α : ℝ) (positive : 0 < α) : DiscreteTopology (normalizedLattice M α positive) :=
  inferInstanceAs (DiscreteTopology (ZLattice.comap ℝ M (dilation α positive).toLinearMap))

instance normalizedLattice_isZLattice (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M]
    (α : ℝ) (positive : 0 < α) : IsZLattice ℝ (normalizedLattice M α positive) :=
  inferInstanceAs (IsZLattice ℝ (ZLattice.comap ℝ M (dilation α positive).toLinearMap))

/-- Under dilation the true determinant changes by the exact power
of the scaling factor in the ambient rank. -/
theorem normalizedLattice_covolume [MeasurableSpace E] [BorelSpace E]
    (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M]
    (α : ℝ) (positive : 0 < α) :
    ZLattice.covolume (normalizedLattice M α positive) volume =
      (α⁻¹) ^ finrank ℝ E * ZLattice.covolume M volume := by
  let e := dilation (E := E) α positive
  let n := finrank ℝ E
  let b : Basis (Fin n) ℤ M := Module.finBasisOfFinrankEq ℤ M (ZLattice.rank ℝ M)
  let c : Basis (Fin n) ℤ (normalizedLattice M α positive) := b.ofZLatticeComap ℝ M e.toLinearEquiv
  let f := (stdOrthonormalBasis ℝ E).toBasis
  have scaled : ((↑) : normalizedLattice M α positive → E) ∘ c =
      fun i => α⁻¹ • (b i : E) := by
    funext i
    change ((b.ofZLatticeComap ℝ M e.toLinearEquiv i : normalizedLattice M α positive) : E) = _
    rw [Basis.ofZLatticeComap_apply]
    exact dilation_symm_apply α positive (b i : E)
  rw [ZLattice.covolume_eq_det_mul_measureReal _ volume c f,
    ZLattice.covolume_eq_det_mul_measureReal _ volume b f, scaled,
    AlternatingMap.map_smul_univ f.det (fun _ => α⁻¹) (fun i => (b i : E))]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, abs_mul,
    abs_of_nonneg (pow_nonneg (inv_nonneg.mpr positive.le) _), mul_assoc]
  rfl

/-- The primal lower bound α becomes unit after actual normalization. -/
theorem normalizedLattice_primal_floor (M : Submodule ℤ E)
    {α : ℝ} (positive : 0 < α) (floor : ∀ x : M, x ≠ 0 → α ≤ ‖(x : E)‖)
    (x : normalizedLattice M α positive) (nonzero : x ≠ 0) : 1 ≤ ‖(x : E)‖ := by
  let y : M := ⟨α • (x : E), x.2⟩
  have xNonzero : (x : E) ≠ 0 := fun zero => nonzero (Subtype.ext zero)
  have yNonzero : y ≠ 0 := fun zero =>
    (smul_ne_zero positive.ne' xNonzero) (congrArg (fun t : M => (t : E)) zero)
  have scaled : α ≤ α * ‖(x : E)‖ := by
    have h := floor y yNonzero
    change α ≤ ‖α • (x : E)‖ at h
    rwa [norm_smul, Real.norm_of_nonneg positive.le] at h
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using scaled) positive

/-- Dual pairing scales oppositely: y/α is a vector of the original
dual whenever y belongs to the normalized dual. -/
theorem normalizedLattice_dual_floor (M : Submodule ℤ E)
    {α : ℝ} (positive : 0 < α) (floor : ∀ y : integralDual M, y ≠ 0 → α⁻¹ ≤ ‖(y : E)‖)
    (y : integralDual (normalizedLattice M α positive)) (nonzero : y ≠ 0) :
    1 ≤ ‖(y : E)‖ := by
  have inDual : α⁻¹ • (y : E) ∈ integralDual M := by
    apply mem_integralDual.mpr
    intro x hx
    have scaledIn : α⁻¹ • x ∈ normalizedLattice M α positive := by
      change α • (α⁻¹ • x) ∈ M
      rwa [smul_smul, mul_inv_cancel₀ positive.ne', one_smul]
    obtain ⟨k, pairing⟩ := mem_integralDual.mp y.2 (α⁻¹ • x) scaledIn
    exact ⟨k, by simpa only [real_inner_smul_left, real_inner_smul_right] using pairing⟩
  let z : integralDual M := ⟨α⁻¹ • (y : E), inDual⟩
  have yNonzero : (y : E) ≠ 0 := fun zero => nonzero (Subtype.ext zero)
  have invPositive : 0 < α⁻¹ := inv_pos.mpr positive
  have zNonzero : z ≠ 0 := fun zero =>
    (smul_ne_zero invPositive.ne' yNonzero) (congrArg (fun t : integralDual M => (t : E)) zero)
  have scaled : α⁻¹ ≤ α⁻¹ * ‖(y : E)‖ := by
    have h := floor z zNonzero
    change α⁻¹ ≤ ‖α⁻¹ • (y : E)‖ at h
    rwa [norm_smul, Real.norm_of_nonneg invPositive.le] at h
  exact le_of_mul_le_mul_left (by simpa only [mul_one] using scaled) invPositive

omit [FiniteDimensional ℝ E] in
/-- A common dilation commutes with Gram–Schmidt. The proof uses the
same characterization by prefix difference and orthogonality as the
primitive factor splice. -/
theorem gramSchmidt_const_smul {n : ℕ} (α : ℝ) (f : Fin n → E) (i : Fin n) :
    gramSchmidt ℝ (fun j => α • f j) i = α • InnerProductSpace.gramSchmidt ℝ f i := by
  let T : E →ₗ[ℝ] E := α • LinearMap.id
  have prefixEq : (prefixSpan f i).map T = prefixSpan (fun j => α • f j) i := by
    change (Submodule.span ℝ (f '' Iio i)).map T =
      Submodule.span ℝ ((fun j => α • f j) '' Iio i)
    rw [Submodule.map_span, Set.image_image]
    rfl
  apply gramSchmidt_eq_of_prefix (fun j => α • f j) i
  · rw [← smul_sub, ← prefixEq]
    exact Submodule.mem_map_of_mem (sub_gramSchmidt_mem_prefix f i)
  · intro j before
    rw [real_inner_smul_left, real_inner_smul_right,
      gramSchmidt_inv_triangular ℝ f before, mul_zero, mul_zero]

/-- Apply the checked coarse matched recursion to the normalized
lattice, and restore the original factor and every actual length. -/
theorem exists_scaled_factor_gs_window [MeasurableSpace E] [BorelSpace E]
    (M : Submodule ℤ E) [DiscreteTopology M] [IsZLattice ℝ M]
    (n : ℕ) (rankPositive : 0 < finrank ℝ E) (dimLe : finrank ℝ E ≤ n)
    {α : ℝ} (positive : 0 < α) (detPower : ZLattice.covolume M volume = α ^ finrank ℝ E)
    (primalFloor : ∀ x : M, x ≠ 0 → α ≤ ‖(x : E)‖)
    (dualFloor : ∀ y : integralDual M, y ≠ 0 → α⁻¹ ≤ ‖(y : E)‖) :
    HasBoundedGSBasis M (α * uniformLo n) (α * uniformHi n) := by
  let N := normalizedLattice M α positive
  let e := ZLattice.comap_equiv ℝ M (dilation (E := E) α positive).toLinearEquiv
  have detOne : ZLattice.covolume N volume = 1 := by
    rw [show N = normalizedLattice M α positive from rfl, normalizedLattice_covolume, detPower,
      ← mul_pow, inv_mul_cancel₀ positive.ne', one_pow]
  obtain ⟨k, b, bWindow⟩ :=
    exists_common_window_of_unit_floors N n rankPositive dimLe detOne
      (normalizedLattice_primal_floor M positive primalFloor)
      (normalizedLattice_dual_floor M positive dualFloor)
  let c := b.map e.symm
  let f : Fin k → E := fun i => b i
  have scaled : (fun i => (c i : E)) = fun i => α • f i := by
    funext i
    have equal := congrArg (fun x : N => (x : E)) (e.apply_symm_apply (b i))
    have equal' : (dilation α positive).symm (c i : E) = f i := equal
    have byDilation := congrArg (fun x : E => dilation α positive x) equal'
    rwa [ContinuousLinearEquiv.apply_symm_apply, dilation_apply] at byDilation
  refine ⟨k, c, fun i => ?_⟩
  have lengths : gsLength c i = α * gsLength b i := by
    change ‖InnerProductSpace.gramSchmidt ℝ (fun j => (c j : E)) i‖ = _
    rw [scaled, gramSchmidt_const_smul, norm_smul, Real.norm_of_nonneg positive.le]
    rfl
  rw [lengths]
  exact ⟨mul_le_mul_of_nonneg_left (bWindow i).1 positive.le,
    mul_le_mul_of_nonneg_left (bWindow i).2 positive.le⟩

end KiwiLean.R189.FactorDilation
