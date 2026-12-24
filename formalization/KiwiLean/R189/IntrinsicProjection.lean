import KiwiLean.R189.LatticeWindings
import KiwiLean.R189.GaussianMoment

/-!
# The projected lattice in its intrinsic perpendicular space

R189 writes the first peeled lattice as π_v L in v⊥ (PROOF.md:118,280).
Here it is a genuine discrete spanning integer lattice in a real
inner-product subspace of dimension h−1, not a lower-rank lattice
silently treated as full in the old ambient space.
-/

noncomputable section

open Set Module Filter
open KiwiLean.R189.MatchedProjection KiwiLean.R189.LatticeWindings
open KiwiLean.R189.LatticeGaussianPoisson KiwiLean.R189.GaussianMoment
open scoped InnerProductSpace

namespace KiwiLean.R189.IntrinsicProjection

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real normal plane, whose scalar restriction is the old ambient
integer normal plane. -/
def realNormalPlane (v : E) : Submodule ℝ E := (innerₗ E v).ker

/-- The projected lattice in the intrinsic normal plane. -/
def intrinsicProject (L : Submodule ℤ E) (v : E) : Submodule ℤ (realNormalPlane v) :=
  ZLattice.comap ℝ (project v L) (realNormalPlane v).subtype

/-- The transverse map with its correct codomain. -/
def transverseToPlane (v : E) (vNonzero : v ≠ 0) : E →ₗ[ℝ] realNormalPlane v :=
  (transverse v).codRestrict (realNormalPlane v) (transverse_mem_normalPlane vNonzero)

theorem transverseToPlane_surjective (v : E) (vNonzero : v ≠ 0) :
    Function.Surjective (transverseToPlane v vNonzero) := by
  intro x
  exact ⟨x, Subtype.ext (transverse_fixes_plane x.2)⟩

/-- Pushing the intrinsic lattice into E gives the literal ambient
projection used in the winding-pair formula. -/
theorem intrinsicProject_map_subtype (L : Submodule ℤ E) {v : E} (vNonzero : v ≠ 0) :
    (intrinsicProject L v).map ((realNormalPlane v).subtype.restrictScalars ℤ) = project v L := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hy
  · intro hx
    obtain ⟨z, _, hz⟩ := mem_project.mp hx
    have perp : x ∈ realNormalPlane v := hz ▸ transverse_mem_normalPlane vNonzero z
    exact ⟨⟨x, perp⟩, hx, rfl⟩

/-- Take the image of the span along the surjective transverse map. -/
theorem intrinsicProject_span_top (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {v : E} (vNonzero : v ≠ 0) :
    Submodule.span ℝ (intrinsicProject L v : Set (realNormalPlane v)) = ⊤ := by
  have coeImage :
      (intrinsicProject L v : Set (realNormalPlane v)) =
        transverseToPlane v vNonzero '' (L : Set E) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy, hxy⟩ := mem_project.mp (show (x : E) ∈ project v L from hx)
      exact ⟨y, hy, Subtype.ext hxy⟩
    · rintro ⟨y, hy, rfl⟩
      exact mem_project.mpr ⟨y, hy, rfl⟩
  rw [coeImage, ← Submodule.map_span, IsZLattice.span_top (L := L), Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (transverseToPlane_surjective v vNonzero)

/-- Transport the centered Gaussian sum along any isometric inclusion.
The map on lattice points is visibly a bijection and preserves norms. -/
theorem theta_isometric_image {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : E →ₗᵢ[ℝ] F) (L : Submodule ℤ E) (s : ℝ) :
    theta L s 0 = theta (L.map (f.toLinearMap.restrictScalars ℤ)) s 0 := by
  let e := Submodule.equivMapOfInjective (f.toLinearMap.restrictScalars ℤ) f.injective L
  rw [theta_eq_tsum_weight, theta_eq_tsum_weight]
  calc
    _ = ∑' x : L, gaussianWeight s (e x : F) := by
      apply tsum_congr
      intro x
      have eCoe : (e x : F) = f x :=
        Submodule.coe_equivMapOfInjective_apply (f.toLinearMap.restrictScalars ℤ) f.injective L x
      rw [eCoe, gaussianWeight, gaussianWeight, f.norm_map]
    _ = _ := e.toEquiv.tsum_eq
      (fun x : L.map (f.toLinearMap.restrictScalars ℤ) => gaussianWeight s (x : F))

/-- In-plane theta at the origin is the ambient theta with exactly the
same projected points and Euclidean norms. -/
theorem intrinsic_theta_eq_ambient (L : Submodule ℤ E) {v : E} (vNonzero : v ≠ 0) (s : ℝ) :
    theta (intrinsicProject L v) s 0 = theta (project v L) s 0 := by
  rw [theta_isometric_image (realNormalPlane v).subtypeₗᵢ,
    Submodule.subtypeₗᵢ_toLinearMap, intrinsicProject_map_subtype L vNonzero]

/-- The intrinsic dual, pushed into the old ambient space, is the
literal intersection of the old dual and the normal plane. -/
theorem intrinsicDual_map_subtype (L : Submodule ℤ E) {v : E} (vNonzero : v ≠ 0) :
    (integralDual (intrinsicProject L v)).map ((realNormalPlane v).subtype.restrictScalars ℤ) =
      integralDual L ⊓ normalPlane v := by
  rw [← dual_project]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨mem_integralDual.mpr fun z hz => ?_, y.2⟩
    have imageMem : z ∈ (intrinsicProject L v).map ((realNormalPlane v).subtype.restrictScalars ℤ) :=
      (intrinsicProject_map_subtype L vNonzero).symm ▸ hz
    obtain ⟨z', hz', hzEq⟩ := imageMem
    obtain ⟨m, hm⟩ := mem_integralDual.mp hy z' hz'
    change (z' : E) = z at hzEq
    refine ⟨m, ?_⟩
    change (m : ℝ) = ⟪(y : E), z⟫_ℝ
    rw [← hzEq]
    exact hm
  · intro hx
    let y : realNormalPlane v := ⟨x, hx.2⟩
    refine ⟨y, mem_integralDual.mpr fun z hz => ?_, rfl⟩
    have memAmbient : (z : E) ∈ project v L := by
      rw [← intrinsicProject_map_subtype L vNonzero]
      exact Submodule.mem_map_of_mem hz
    obtain ⟨m, hm⟩ := mem_integralDual.mp hx.1 (z : E) memAmbient
    exact ⟨m, by simpa only [Submodule.coe_inner, y] using hm⟩

/-- The next intrinsic dual has the theta mass of the already checked
relative ambient dual. -/
theorem intrinsic_dual_theta_eq_ambient (L : Submodule ℤ E) {v : E} (vNonzero : v ≠ 0) (s : ℝ) :
    theta (integralDual (intrinsicProject L v)) s 0 =
      theta (integralDual L ⊓ normalPlane v) s 0 := by
  rw [theta_isometric_image (realNormalPlane v).subtypeₗᵢ,
    Submodule.subtypeₗᵢ_toLinearMap, intrinsicDual_map_subtype L vNonzero]

variable [FiniteDimensional ℝ E]

/-- The plane is the kernel of a surjective scalar functional. -/
theorem realNormalPlane_finrank {v : E} (vNonzero : v ≠ 0) :
    Module.finrank ℝ (realNormalPlane v) = Module.finrank ℝ E - 1 := by
  have normSquaredNonzero : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr vNonzero)
  have onto : Function.Surjective (innerₗ E v) := by
    intro q
    refine ⟨(q / ‖v‖ ^ 2) • v, ?_⟩
    change ⟪v, (q / ‖v‖ ^ 2) • v⟫_ℝ = q
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ normSquaredNonzero]
  have dim := (innerₗ E v).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, Module.finrank_self] at dim
  change 1 + Module.finrank ℝ (realNormalPlane v) = Module.finrank ℝ E at dim
  omega

/-- The actual ambient projection is discrete. A compact near-zero
set of projected points is finite because the summable projected
Gaussian terms over it are bounded below by a fixed positive number. -/
theorem ambientProject_discrete (L : Submodule ℤ E) [DiscreteTopology L]
    (v : L) (vNonzero : (v : E) ≠ 0) : DiscreteTopology (project (v : E) L) := by
  let Q := project (v : E) L
  let K : Set Q := {x | ‖(x : E)‖ ≤ 1}
  have sum := summable_projected_gaussian L (by norm_num : (0 : ℝ) < 1) v vNonzero
  have eventuallySmall : ∀ᶠ x : Q in Filter.cofinite, Real.exp (-(1 : ℝ) * ‖(x : E)‖ ^ 2) < Real.exp (-1) :=
    sum.tendsto_cofinite_zero (Iio_mem_nhds (Real.exp_pos _))
  have smallFinite : K.Finite := by
    refine (Filter.mem_cofinite.mp eventuallySmall).subset fun x hx => ?_
    change ¬ Real.exp (-(1 : ℝ) * ‖(x : E)‖ ^ 2) < Real.exp (-1)
    have square := (sq_le_sq₀ (norm_nonneg (x : E)) (by norm_num : (0 : ℝ) ≤ 1)).mpr hx
    exact not_lt_of_ge (Real.exp_le_exp.mpr (by linarith only [square]))
  have ident : Metric.ball (0 : Q) 1 \ (K \ ({0} : Set Q)) = {0} := by
    ext x
    constructor
    · intro hx
      have inside : ‖(x : E)‖ < 1 := by
        simpa only [Metric.mem_ball, dist_zero_right, ← Submodule.norm_coe] using hx.1
      by_contra notZero
      exact hx.2 ⟨inside.le, notZero⟩
    · rintro rfl
      refine ⟨Metric.mem_ball_self (by norm_num), ?_⟩
      simp
  rw [discreteTopology_iff_isOpen_singleton_zero, ← ident]
  exact Metric.isOpen_ball.sdiff (smallFinite.subset Set.sdiff_subset).isClosed

/-- The intrinsic real projection inherits discreteness through its
isometric inclusion into the ambient projection. -/
theorem intrinsicProject_discrete (L : Submodule ℤ E) [DiscreteTopology L]
    (v : L) (vNonzero : (v : E) ≠ 0) : DiscreteTopology (intrinsicProject L (v : E)) := by
  have : DiscreteTopology (project (v : E) L) := ambientProject_discrete L v vNonzero
  exact ZLattice.comap_discreteTopology ℝ (project (v : E) L)
    (realNormalPlane (v : E)).subtypeₗᵢ.continuous
    (realNormalPlane (v : E)).subtypeₗᵢ.injective

/-- Install both parts of the next lattice contract for the literal
intrinsic projection. No lattice axiom is assumed for the projection. -/
theorem intrinsicProject_isZLattice (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (v : L) (vNonzero : (v : E) ≠ 0) :
    let _ := intrinsicProject_discrete L v vNonzero
    IsZLattice ℝ (intrinsicProject L (v : E)) := by
  intro projectedDiscrete
  exact ⟨intrinsicProject_span_top L vNonzero⟩

end KiwiLean.R189.IntrinsicProjection
