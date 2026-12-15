import KiwiLean.R189.PeelFrame
import KiwiLean.R189.PrimitiveBasis
import KiwiLean.R189.AdaptedCovolume
import KiwiLean.R189.IntrinsicPeel

/-!
# Actual covolume of the intrinsic projected lattice

For a saturated primitive lattice point v, the intrinsic lattice in
v⊥ has covolume D/‖v‖. This applies the adapted determinant formula
to actual orthonormal coordinates of the original lattice and the
actual integer span of projected remaining basis vectors, exactly
the first matched step of R189 PROOF.md:280.
-/

noncomputable section

open Set Module MeasureTheory
open KiwiLean.R189.PrimitiveBasis KiwiLean.R189.AdaptedCovolume
open KiwiLean.R189.IntrinsicProjection KiwiLean.R189.PeelFrame KiwiLean.R189.IntrinsicPeel
open KiwiLean.R189.LatticeGaussianPoisson KiwiLean.R189.MatchedProjection
open KiwiLean.R189.WindingOutsideScales KiwiLean.R189.WindingShell

namespace KiwiLean.R189.IntrinsicCovolume

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The covolume of the true projected lattice is the original covolume
divided by the length of the primitive first vector. -/
theorem intrinsicProject_covolume_eq (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {v : L}
    (vNonzero : (v : E) ≠ 0) (primitive : SaturatedLine L v) :
    let plane := realNormalPlane (v : E)
    let _ : MeasurableSpace plane := borel plane
    let _ : BorelSpace plane := ⟨rfl⟩
    ZLattice.covolume (intrinsicProject L (v : E)) volume = ZLattice.covolume L volume / ‖(v : E)‖ := by
  intro plane planeMeasurability planeBorel
  have vNe : v ≠ 0 := fun hz => vNonzero (by rw [hz]; exact Submodule.coe_zero)
  obtain ⟨n, b, basisHead⟩ := exists_basis_starting_with vNe primitive
  have hDim : Module.finrank ℝ E = n + 1 := by
    rw [← ZLattice.rank ℝ L]
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b
  obtain ⟨tail, frame, firstFrame, tailFrame⟩ := exists_aligned_frames vNonzero hDim
  let A := orthonormalRows frame (b.ofZLatticeBasis ℝ L)
  have nonsingular : A.det ≠ 0 := orthonormalRows_nonsingular frame (b.ofZLatticeBasis ℝ L)
  have AEntry (i j : Fin (n + 1)) : A i j = frame.toBasis.repr (b i : E) j := by
    unfold A
    rw [orthonormalRows_apply, b.ofZLatticeBasis_apply ℝ L i]
  have head : A 0 0 = ‖(v : E)‖ := by
    rw [AEntry, basisHead]
    exact aligned_head_coordinate vNonzero frame firstFrame
  have axis (j : Fin n) : A 0 j.succ = 0 := by
    rw [AEntry, basisHead]
    exact aligned_tail_coordinate_normal tail frame tailFrame j
  have tailNonsingular : (tailBlock A).det ≠ 0 :=
    right_ne_zero_of_mul ((det_axis_row A axis) ▸ nonsingular)
  let f : Fin n → plane := fun i => transverseToPlane (v : E) vNonzero (b i.succ : E)
  have tailEntry (i j : Fin n) :
      (tailBlock A) i j = tail.toBasis.repr (f i) j := by
    change A i.succ j.succ = _
    rw [AEntry]
    exact (aligned_tail_coordinate vNonzero tail frame tailFrame (b i.succ : E) j).symm
  have tailIndependent : LinearIndependent ℝ f := by
    apply LinearIndependent.of_comp tail.toBasis.equivFun.toLinearMap
    have values :
        (tail.toBasis.equivFun.toLinearMap ∘ f) = (tailBlock A : Fin n → Fin n → ℝ) := by
      funext i j
      exact (tailEntry i j).symm
    rw [values]
    exact Matrix.linearIndependent_rows_of_det_ne_zero tailNonsingular
  have tailDim : Fintype.card (Fin n) = Module.finrank ℝ plane := by
    change Fintype.card (Fin n) = Module.finrank ℝ (realNormalPlane (v : E))
    rw [Fintype.card_fin, realNormalPlane_finrank vNonzero, hDim]
    omega
  let c := basisOfLinearIndependentOfCardEqFinrank' (K := ℝ) f tailIndependent tailDim
  have cCoe : (c : Fin n → plane) = f := coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
  have latticeTail : intrinsicProject L (v : E) = Submodule.span ℤ (Set.range c) := by
    rw [cCoe]
    exact intrinsicProject_eq_tail_span L vNonzero b basisHead
  have coordinateTail : orthonormalRows tail c = tailBlock A := by
    ext i j
    rw [orthonormalRows_apply, congrFun cCoe i]
    exact (tailEntry i j).symm
  have coordProj :
      ZLattice.covolume (intrinsicProject L (v : E)) volume =
        ZLattice.covolume (rowLattice (tailBlock A)) := by
    rw [latticeTail, ← covolume_orthonormal_coordinates tail c, coordinateTail]
  have coordL : ZLattice.covolume (rowLattice A) = ZLattice.covolume L volume :=
    covolume_zlattice_basis_coordinates frame L b
  have core :
      ZLattice.covolume (rowLattice (tailBlock A)) =
        ZLattice.covolume (rowLattice A) / |A 0 0| := by
    have raw := covolume_project_axis_row A nonsingular axis
    rwa [project_axis_row A axis] at raw
  rw [coordProj, core, coordL, head, abs_of_nonneg (norm_nonneg _)]

/-- The complete output of the first geometric peel: the actual
selected point, the intrinsic next lattice and two mass bounds, and
its exact Euclidean covolume. Iteration uses further scale estimates. -/
theorem exists_intrinsic_peel_with_covolume (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {σ B s : ℝ}
    (P : PeelScales (Module.finrank ℝ E) σ B s)
    (covolumeLower : (1 / 10 : ℝ) ≤ ZLattice.covolume L volume)
    (massL : theta L σ 0 ≤ 2) (massDual : theta (integralDual L) σ 0 ≤ 2) :
    ∃ v ∈ goodShell L B, SaturatedLine L v.1 ∧
      let plane := realNormalPlane (v.1 : E)
      let next := intrinsicProject L (v.1 : E)
      let _ : MeasurableSpace plane := borel plane
      let _ : BorelSpace plane := ⟨rfl⟩
      Module.finrank ℝ plane = Module.finrank ℝ E - 1 ∧
        DiscreteTopology next ∧ Submodule.span ℝ (next : Set plane) = ⊤ ∧
        theta next s 0 < 2 ∧ theta (integralDual next) s 0 ≤ 2 ∧
        ZLattice.covolume next volume = ZLattice.covolume L volume / ‖(v.1 : E)‖ := by
  obtain ⟨v, inShell, primitive, dim, discrete, spans, primal, dual⟩ :=
    exists_primitive_intrinsic_peel L P covolumeLower massL massDual
  have vNonzero : (v.1 : E) ≠ 0 := fun hv => v.2 (Subtype.ext hv)
  exact ⟨v, inShell, primitive, dim, discrete, spans, primal, dual,
    intrinsicProject_covolume_eq L vNonzero primitive⟩

end KiwiLean.R189.IntrinsicCovolume
