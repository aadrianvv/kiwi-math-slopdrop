import KiwiLean.R189.IntrinsicCovolume
import KiwiLean.R189.PrimitiveDualLayers

/-!
# The residual zero layer after the dual peel

The integral dual is a genuine lattice and its Euclidean covolume is
reciprocal. Inside the actual intrinsic plane of the second peel, the
dual of the projected dual is exactly the original lattice's zero
slice. This is R189 PROOF.md:301–309, including actual normalized
covolume and mass transport, not the scalar second-width choice.
-/

noncomputable section

open Set Module MeasureTheory LinearMap
open KiwiLean.R189.MatchedProjection KiwiLean.R189.GaussianMoment
open KiwiLean.R189.LatticeGaussianPoisson KiwiLean.R189.PrimitiveBasis
open KiwiLean.R189.PrimitiveDualLayers KiwiLean.R189.AdaptedCovolume
open KiwiLean.R189.IntrinsicProjection KiwiLean.R189.IntrinsicCovolume KiwiLean.R189.IntrinsicPeel
open KiwiLean.R189.WindingOutsideScales KiwiLean.R189.WindingShellCore KiwiLean.R189.WindingShell
open scoped InnerProductSpace

namespace KiwiLean.R189.MatchedZeroLayer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Full span of the actual integral dual via the dual basis of any
real basis obtained from an integer lattice basis. -/
theorem integralDual_span_top (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    Submodule.span ℝ (integralDual L : Set E) = ⊤ := by
  let b := Free.chooseBasis ℤ L
  let ambient := b.ofZLatticeBasis ℝ L
  let : Finite (Free.ChooseBasisIndex ℤ L) := Module.Finite.finite_basis b
  let form : LinearMap.BilinForm ℝ E := innerₗ E
  have nondegenerate : form.Nondegenerate := by
    constructor
    · intro x hx
      exact inner_self_eq_zero.mp (hx x)
    · intro x hx
      exact inner_self_eq_zero.mp (hx x)
  let dual := BilinForm.dualBasis form nondegenerate ambient
  have basisDual : integralDual L = Submodule.span ℤ (Set.range dual) := calc
    _ = integralDual (Submodule.span ℤ (Set.range ambient)) :=
      congrArg integralDual (b.ofZLatticeBasis_span ℝ).symm
    _ = _ := BilinForm.dualSubmodule_span_of_basis form nondegenerate ambient
  rw [basisDual]
  exact ZSpan.span_top dual

/-- A genuine real lattice has a genuine integral dual lattice. -/
theorem integralDual_isZLattice (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    let _ := integralDual_discrete L
    IsZLattice ℝ (integralDual L) := by
  intro inst
  exact ⟨integralDual_span_top L⟩

/-- The old lattice's zero layer, as a lattice in the intrinsic plane,
not as a full lattice in the old ambient space. -/
def intrinsicZeroLayer (L : Submodule ℤ E) (w : E) : Submodule ℤ (realNormalPlane w) :=
  ZLattice.comap ℝ L (realNormalPlane w).subtype

omit [FiniteDimensional ℝ E] in
theorem intrinsicZeroLayer_map_subtype (L : Submodule ℤ E) (w : E) :
    (intrinsicZeroLayer L w).map ((realNormalPlane w).subtype.restrictScalars ℤ) =
      L ⊓ normalPlane w := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, y.2⟩
  · rintro ⟨hx, perp⟩
    exact ⟨⟨x, perp⟩, hx, rfl⟩

omit [FiniteDimensional ℝ E] in
theorem intrinsicZeroLayer_discrete (L : Submodule ℤ E) [DiscreteTopology L] (w : E) :
    DiscreteTopology (intrinsicZeroLayer L w) :=
  ZLattice.comap_discreteTopology ℝ L
    (realNormalPlane w).subtypeₗᵢ.continuous (realNormalPlane w).subtypeₗᵢ.injective

/-- The exact dual-of-projection and biduality identity in the intrinsic
plane, used for the matched second peel. -/
theorem dual_projected_dual_eq_zeroLayer (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {w : E} (wNonzero : w ≠ 0) :
    integralDual (intrinsicProject (integralDual L) w) = intrinsicZeroLayer L w := by
  let incl := (realNormalPlane w).subtype.restrictScalars ℤ
  have inclInjective : Function.Injective incl := Subtype.val_injective
  apply Submodule.map_injective_of_injective inclInjective
  rw [intrinsicDual_map_subtype (integralDual L) wNonzero,
    integralDual_integralDual L, intrinsicZeroLayer_map_subtype]

/-- The actual zero-layer lattice has full real span in its plane
because it is the dual of the genuine projected dual lattice. -/
theorem intrinsicZeroLayer_isZLattice (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (w : integralDual L) (wNonzero : (w : E) ≠ 0) :
    let _ := intrinsicZeroLayer_discrete L (w : E)
    IsZLattice ℝ (intrinsicZeroLayer L (w : E)) := by
  intro sliceDiscrete
  have : DiscreteTopology (integralDual L) := integralDual_discrete L
  have : IsZLattice ℝ (integralDual L) := integralDual_isZLattice L
  have : DiscreteTopology (intrinsicProject (integralDual L) (w : E)) :=
    intrinsicProject_discrete (integralDual L) w wNonzero
  have : IsZLattice ℝ (intrinsicProject (integralDual L) (w : E)) :=
    intrinsicProject_isZLattice (integralDual L) w wNonzero
  refine ⟨?_⟩
  rw [← dual_projected_dual_eq_zeroLayer L wNonzero]
  exact integralDual_span_top _

/-- The other direction is genuine biduality on the projected dual
lattice, not a second geometric assumption. -/
theorem zeroLayer_dual_eq_projected_dual (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (w : integralDual L) (wNonzero : (w : E) ≠ 0) :
    integralDual (intrinsicZeroLayer L (w : E)) = intrinsicProject (integralDual L) (w : E) := by
  have : DiscreteTopology (integralDual L) := integralDual_discrete L
  have : IsZLattice ℝ (integralDual L) := integralDual_isZLattice L
  have : DiscreteTopology (intrinsicProject (integralDual L) (w : E)) :=
    intrinsicProject_discrete (integralDual L) w wNonzero
  have : IsZLattice ℝ (intrinsicProject (integralDual L) (w : E)) :=
    intrinsicProject_isZLattice (integralDual L) w wNonzero
  rw [← dual_projected_dual_eq_zeroLayer L wNonzero, integralDual_integralDual]

/-- The same two Gaussian-mass estimates from the second peel, now
on the genuine zero layer and its intrinsic integral dual. -/
theorem intrinsicZeroLayer_mass (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (w : integralDual L) (wNonzero : (w : E) ≠ 0) (s : ℝ)
    (projectedSmall : theta (intrinsicProject (integralDual L) (w : E)) s 0 < 2)
    (projectedDualSmall : theta (integralDual (intrinsicProject (integralDual L) (w : E))) s 0 ≤ 2) :
    theta (intrinsicZeroLayer L (w : E)) s 0 ≤ 2 ∧
      theta (integralDual (intrinsicZeroLayer L (w : E))) s 0 < 2 := by
  exact ⟨by rwa [← dual_projected_dual_eq_zeroLayer L wNonzero],
    by rwa [zeroLayer_dual_eq_projected_dual L w wNonzero]⟩

variable [MeasurableSpace E] [BorelSpace E]

/-- Intrinsic Euclidean covolume of a genuine integral dual. The frame and
integer lattice basis required by the determinant proof are obtained
from the actual spaces; neither is a supplied coordinate choice. -/
theorem integralDual_covolume_eq_inv (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    ZLattice.covolume (integralDual L) volume = (ZLattice.covolume L volume)⁻¹ := by
  classical
  let b := Free.chooseBasis ℤ L
  let ι := Free.ChooseBasisIndex ℤ L
  let : Finite ι := Module.Finite.finite_basis b
  let : Fintype ι := Fintype.ofFinite ι
  have card : Fintype.card ι = Module.finrank ℝ E := by
    rw [← ZLattice.rank ℝ L]
    exact (Module.finrank_eq_card_basis b).symm
  let frame := (stdOrthonormalBasis ℝ E).reindex (Fintype.equivFinOfCardEq card).symm
  exact covolume_dual frame L b

/-- The covolume of the genuine intrinsic residual slice is multiplied
by ‖w‖. Apply the actual first projection covolume theorem to the dual,
then take the intrinsic dual and use reciprocal Euclidean covolume. -/
theorem intrinsicZeroLayer_covolume_eq_mul (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {w : integralDual L}
    (wNonzero : (w : E) ≠ 0) (primitive : SaturatedLine (integralDual L) w) :
    let plane := realNormalPlane (w : E)
    let _ : MeasurableSpace plane := borel plane
    let _ : BorelSpace plane := ⟨rfl⟩
    ZLattice.covolume (intrinsicZeroLayer L (w : E)) volume =
      ZLattice.covolume L volume * ‖(w : E)‖ := by
  intro plane planeMeas planeBorel
  let D := integralDual L
  let T := intrinsicProject D (w : E)
  have : DiscreteTopology D := integralDual_discrete L
  have : IsZLattice ℝ D := integralDual_isZLattice L
  have : DiscreteTopology T := intrinsicProject_discrete D w wNonzero
  have : IsZLattice ℝ T := intrinsicProject_isZLattice D w wNonzero
  have volProj : ZLattice.covolume T volume = ZLattice.covolume D volume / ‖(w : E)‖ :=
    intrinsicProject_covolume_eq D wNonzero primitive
  rw [← dual_projected_dual_eq_zeroLayer L wNonzero, integralDual_covolume_eq_inv T, volProj,
    integralDual_covolume_eq_inv L, inv_div, div_inv_eq_mul, mul_comm]

/-- A matched dual length restores the determinant interval exactly,
without rescaling the intrinsic residual lattice. -/
theorem intrinsicZeroLayer_covolume_between (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {w : integralDual L}
    (wNonzero : (w : E) ≠ 0) (primitive : SaturatedLine (integralDual L) w)
    (lower : (ZLattice.covolume L volume)⁻¹ / 2 ≤ ‖(w : E)‖)
    (upper : ‖(w : E)‖ ≤ 2 * (ZLattice.covolume L volume)⁻¹) :
    let plane := realNormalPlane (w : E)
    let _ : MeasurableSpace plane := borel plane
    let _ : BorelSpace plane := ⟨rfl⟩
    (1 / 2 : ℝ) ≤ ZLattice.covolume (intrinsicZeroLayer L (w : E)) volume ∧
      ZLattice.covolume (intrinsicZeroLayer L (w : E)) volume ≤ 2 := by
  intro plane planeMeas planeBorel
  let D := ZLattice.covolume L volume
  have DPositive : 0 < D := ZLattice.covolume_pos L volume
  rw [intrinsicZeroLayer_covolume_eq_mul L wNonzero primitive]
  change (1 / 2 : ℝ) ≤ D * ‖(w : E)‖ ∧ D * ‖(w : E)‖ ≤ 2
  constructor
  · calc
      _ = D * (D⁻¹ / 2) := by field_simp [DPositive.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left lower DPositive.le
  · calc
      _ ≤ D * (2 * D⁻¹) := mul_le_mul_of_nonneg_left upper DPositive.le
      _ = _ := by field_simp [DPositive.ne']

/-- The second geometric peel, given its exact width and center
conditions. The actual output is the original lattice's zero layer of
rank h−1 with both correct masses and determinant in [1/2, 2]. -/
theorem exists_second_dual_peel (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {σ B s : ℝ}
    (P : PeelScales (Module.finrank ℝ E) σ B s)
    (dualCovolumeLower : (1 / 10 : ℝ) ≤ (ZLattice.covolume L volume)⁻¹)
    (center : shellRadius (Module.finrank ℝ E) B = (ZLattice.covolume L volume)⁻¹)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2) :
    ∃ w ∈ goodShell (integralDual L) B, SaturatedLine (integralDual L) w.1 ∧
      let plane := realNormalPlane (w.1 : E)
      let next := intrinsicZeroLayer L (w.1 : E)
      let _ : MeasurableSpace plane := borel plane
      let _ : BorelSpace plane := ⟨rfl⟩
      Module.finrank ℝ plane = Module.finrank ℝ E - 1 ∧
        DiscreteTopology next ∧ Submodule.span ℝ (next : Set plane) = ⊤ ∧
        theta next s 0 ≤ 2 ∧ theta (integralDual next) s 0 < 2 ∧
        ZLattice.covolume next volume = ZLattice.covolume L volume * ‖(w.1 : E)‖ ∧
        (1 / 2 : ℝ) ≤ ZLattice.covolume next volume ∧ ZLattice.covolume next volume ≤ 2 := by
  have : DiscreteTopology (integralDual L) := integralDual_discrete L
  have : IsZLattice ℝ (integralDual L) := integralDual_isZLattice L
  have inputCovolume : (1 / 10 : ℝ) ≤ ZLattice.covolume (integralDual L) volume :=
    (integralDual_covolume_eq_inv L).symm ▸ dualCovolumeLower
  have inputDualMass : theta (integralDual (integralDual L)) σ 0 ≤ 2 :=
    (integralDual_integralDual L).symm ▸ massL
  obtain ⟨w, inShell, primitive, rank, _, _, smallProj, smallProjDual⟩ :=
    exists_primitive_intrinsic_peel (integralDual L) P inputCovolume massDual inputDualMass
  have wNonzero : (w.1 : E) ≠ 0 := fun hz => w.2 (Subtype.ext hz)
  have layerDiscrete := intrinsicZeroLayer_discrete L (w.1 : E)
  have layerSpans := (intrinsicZeroLayer_isZLattice L w.1 wNonzero).span_top
  have masses := intrinsicZeroLayer_mass L w.1 wNonzero s smallProj smallProjDual
  have volumeEq := intrinsicZeroLayer_covolume_eq_mul L wNonzero primitive
  have lengths : (ZLattice.covolume L volume)⁻¹ / 2 ≤ ‖(w.1 : E)‖ ∧
      ‖(w.1 : E)‖ ≤ 2 * (ZLattice.covolume L volume)⁻¹ := by
    change shellRadius (Module.finrank ℝ E) B / 2 ≤ ‖(w.1 : E)‖ ∧
      ‖(w.1 : E)‖ ≤ 2 * shellRadius (Module.finrank ℝ E) B at inShell
    simpa only [center] using inShell
  have recovered := intrinsicZeroLayer_covolume_between L wNonzero primitive lengths.1 lengths.2
  exact ⟨w, inShell, primitive, rank, layerDiscrete, layerSpans,
    masses.1, masses.2, volumeEq, recovered.1, recovered.2⟩

end KiwiLean.R189.MatchedZeroLayer
