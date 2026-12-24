import KiwiLean.R189.MatchedPrimalDualPeel

/-!
# Deterministic intrinsic geometry of matched shell peels

The input is the two single-peel shell conclusions, not a covolume
or span identity for the residual. The latter are derived from the
actual orthogonal projections, duality, and primitive zero layer.
This lemma deliberately does not prove either single-peel estimate.
-/

open Module MeasureTheory Set
open KiwiLean.R189.LatticeGaussianPoisson KiwiLean.R189.MatchedProjection
open KiwiLean.R189.PrimitiveBasis KiwiLean.R189.WindingShell
open KiwiLean.R189.WindingShellCore KiwiLean.R189.IntrinsicProjection
open KiwiLean.R189.WindingExpectation
open KiwiLean.R189.IntrinsicCovolume KiwiLean.R189.MatchedZeroLayer
open KiwiLean.R189.SecondPeelScales

namespace KiwiLean.R189.MatchedGeometryOfPeels

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1200000 in
theorem intrinsic_matched_geometry (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (v : NonzeroPoint L) (vPrim : SaturatedLine L v.1)
    (hLarge : 3 ≤ finrank ℝ E) (t : ℝ) :
    let D := ZLattice.covolume L volume
    let P := realNormalPlane (v.1 : E)
    let X := intrinsicProject L (v.1 : E)
    let _ : MeasurableSpace P := borel P
    let _ : BorelSpace P := ⟨rfl⟩
    ∀ (w : NonzeroPoint (integralDual X)),
      w ∈ goodShell (integralDual X) (secondWidth (finrank ℝ E) ‖(v.1:E)‖ D) →
      SaturatedLine (integralDual X) w.1 →
      theta (intrinsicProject (integralDual X) (w.1:P)) t 0 < 2 →
      theta (integralDual (intrinsicProject (integralDual X) (w.1:P))) t 0 ≤ 2 →
      let Q := realNormalPlane (w.1 : P)
      let Y := intrinsicZeroLayer X (w.1 : P)
      let _ : MeasurableSpace Q := borel Q
      let _ : BorelSpace Q := ⟨rfl⟩
      finrank ℝ Q = finrank ℝ E - 2 ∧
      DiscreteTopology Y ∧ Submodule.span ℝ (Y : Set Q) = ⊤ ∧
      theta Y t 0 ≤ 2 ∧ theta (integralDual Y) t 0 < 2 ∧
      ZLattice.covolume Y volume = D * ‖(w.1:P)‖ / ‖(v.1:E)‖ ∧
      (1/2 : ℝ) ≤ ZLattice.covolume Y volume ∧ ZLattice.covolume Y volume ≤ 2 := by
  intro D P X instP borelP w shell wPrim projSmall projDualSmall Q Y instQ borelQ
  have vz : (v.1:E) ≠ 0 := fun hz => v.2 (Subtype.ext hz)
  have wz : (w.1:P) ≠ 0 := fun hz => w.2 (Subtype.ext hz)
  let : DiscreteTopology X := intrinsicProject_discrete L v.1 vz
  let : IsZLattice ℝ X := intrinsicProject_isZLattice L v.1 vz
  have firstR : finrank ℝ P = finrank ℝ E-1 := realNormalPlane_finrank vz
  have secondR : finrank ℝ Q = finrank ℝ P-1 := realNormalPlane_finrank wz
  have rank : finrank ℝ Q = finrank ℝ E-2 := by rw [secondR,firstR]; omega
  have discrete := intrinsicZeroLayer_discrete X (w.1:P)
  have spans := (intrinsicZeroLayer_isZLattice X w.1 wz).span_top
  have masses := intrinsicZeroLayer_mass X w.1 wz t projSmall projDualSmall
  have firstD : ZLattice.covolume X volume = D / ‖(v.1:E)‖ :=
    intrinsicProject_covolume_eq L vz vPrim
  have secondD : ZLattice.covolume Y volume = ZLattice.covolume X volume * ‖(w.1:P)‖ :=
    intrinsicZeroLayer_covolume_eq_mul X wz wPrim
  have Dback : ZLattice.covolume Y volume = D * ‖(w.1:P)‖ / ‖(v.1:E)‖ := by
    rw [secondD,firstD]
    ring
  have center : shellRadius (finrank ℝ P) (secondWidth (finrank ℝ E) ‖(v.1:E)‖ D) =
      (ZLattice.covolume X volume)⁻¹ := by
    rw [firstR, second_shellRadius_eq hLarge, firstD, inv_div]
  have lengths : (ZLattice.covolume X volume)⁻¹ / 2 ≤ ‖(w.1:P)‖ ∧
      ‖(w.1:P)‖ ≤ 2 * (ZLattice.covolume X volume)⁻¹ := by
    change shellRadius (finrank ℝ P) (secondWidth (finrank ℝ E) ‖(v.1:E)‖ D) / 2 ≤
        ‖(w.1:P)‖ ∧ ‖(w.1:P)‖ ≤ 2 * shellRadius (finrank ℝ P)
          (secondWidth (finrank ℝ E) ‖(v.1:E)‖ D) at shell
    simpa only [center] using shell
  have recovered := intrinsicZeroLayer_covolume_between X wz wPrim lengths.1 lengths.2
  exact ⟨rank, discrete, spans, masses.1, masses.2, Dback, recovered.1, recovered.2⟩

end

end KiwiLean.R189.MatchedGeometryOfPeels
