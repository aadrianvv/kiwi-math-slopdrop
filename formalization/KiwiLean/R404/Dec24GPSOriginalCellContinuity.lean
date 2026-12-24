import KiwiLean.R404.Dec24GPSOriginalNullArea
import KiwiLean.R404.Dec24GPSNativeAtomicLaw
import KiwiLean.R404.Dec24GPSDeterministicFootprint

/-! Original critical state/area convergence alone gives all mesh-cell
readouts of the single annular area. In particular no conformal covariance
or off-centre supports are assumed, even though the same random area can
be singular with respect to Lebesgue measure. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R404.UnmarkedArea
open KiwiLean.R404.Triangular.AreaAmplitude KiwiLean.R398.Arm Pivotal
open scoped ENNReal NNReal Topology BoundedContinuousFunction

local notation "E" => ℝ × ℝ
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
local instance nativeBorelPair : MeasurableSpace (X × FiniteMeasure E) := borel _
local instance nativeBorelPairOK : BorelSpace (X × FiniteMeasure E) := ⟨rfl⟩

theorem finite_map_inverse (T : E ≃ₜ E) (ν : FiniteMeasure E) :
    (ν.map T.symm).map T = ν := by
  apply Subtype.ext
  change Measure.map T (Measure.map T.symm (ν:Measure E)) = _
  rw [Measure.map_map T.continuous.measurable T.symm.continuous.measurable]
  have e : ((T:E→E) ∘ (T.symm:E→E)) = id := funext (fun z => T.apply_symm_apply z)
  rw [e,Measure.map_id]
  rfl

/-- Every single original GPS state/annular area law on its standard weak
product determines the joint convergence with an actual cell readout.
The microscopic second coordinate is exactly the original closed-hexagon
count in physical coordinates. The only required regularity of the fixed
axial observation cell is *deterministic* Lebesgue-null compact frontier. -/
theorem dominated_annulus_read_no_covariance [SecondCountableTopology X]
    (T : E ≃ₜ E) (Q : ProbabilityMeasure X)
    (raw : ℕ → ArmLabels → X × FiniteMeasure E) (mr : ∀ n, Measurable (raw n))
    (area : X → FiniteMeasure E) (ma : Measurable (fun x => (x,area x)))
    (joint : Tendsto (fun n => ProbabilityMeasure.map (⟨shortcutUniformProduct,inferInstance⟩ : ProbabilityMeasure ArmLabels) (raw n))
       atTop (𝓝 (Q.map (fun x => (x,area x)))))
    {R : ℕ→ℝ} (rp : ∀ n, 0<R n) (grow : Tendsto R atTop atTop)
    {b : ℝ} (bp : 0<b) (c : EuclideanSpace ℝ (Fin 2)) {p k : ℝ} (kp : 0<k)
    (positive : ∀ r : ℝ, 0<r → 0<gpsAreaBox r)
    (box : Tendsto (fun r : ℝ => r^p*gpsAreaBox r) atTop (𝓝 k))
    (dominated : ∀ n v (φ : E →ᵇ ℝ≥0), ((raw n v).2.map T).testAgainstNN φ ≤
      (rawAnnulusMass (R n) b c (originalGPSCount (rp n) (positive _ (rp n)))
        (shortcutThresholdConfig critical v)).testAgainstNN φ)
    (C : Set E) (mc : MeasurableSet C) (compact : IsCompact (frontier C))
    (null : (volume : Measure E) (frontier C) = 0) :
    let P := (⟨shortcutUniformProduct,inferInstance⟩ : ProbabilityMeasure ArmLabels)
    let cell := T ⁻¹' C
    Tendsto (fun n => ProbabilityMeasure.map P (fun v => ((raw n v).1,((raw n v).2 : Measure E).real cell))) atTop
      (𝓝 (Q.map (fun x => (x,(area x : Measure E).real cell)))) := by
  dsimp only
  let A (z : X × FiniteMeasure E) := z.2.map T
  have ca : Continuous A := (FiniteMeasure.continuous_map T.continuous).comp continuous_snd
  have edge := native_subannulus_null_for_compact_sets A ca (Q.map (fun x => (x,area x)))
    raw mr joint rp grow bp c kp positive box dominated (frontier C) compact null
  let bad : Set (X × FiniteMeasure E) := {w | (A w : Measure E) (frontier C) ≠ 0}
  have mb : MeasurableSet bad := (measurableSet_eq_fun
    ((Measure.measurable_coe isClosed_frontier.measurableSet).comp
      (measurable_subtype_coe.comp (finite_area_measurable_of_continuous ca))) measurable_const).compl
  have zero : ((Q : Measure X).map (fun x => (x,area x))) bad = 0 := ae_iff.mp edge
  rw [Measure.map_apply ma mb] at zero
  have pull : ∀ᵐ x ∂(Q : Measure X), (A (x,area x) : Measure E) (frontier C) = 0 := ae_iff.mpr zero
  have clear : ∀ᵐ x ∂(Q : Measure X), (area x : Measure E) (frontier (T ⁻¹' C)) = 0 := by
    filter_upwards [pull] with x hx
    change ((area x).map T : Measure E) (frontier C) = 0 at hx
    rwa [(area x).map_apply' T.continuous.measurable.aemeasurable isClosed_frontier.measurableSet,T.preimage_frontier] at hx
  exact observed_cell_from_original_annulus _ Q raw mr area ma joint (T ⁻¹' C)
    (mc.preimage T.continuous.measurable) clear

/-- Every single original GPS state/annular area law on its standard weak
product determines the joint convergence with an actual cell readout.
The microscopic second coordinate is exactly the original closed-hexagon
count in physical coordinates. The only required regularity of the fixed
axial observation cell is *deterministic* Lebesgue-null compact frontier. -/
theorem original_annulus_read_no_covariance [SecondCountableTopology X]
    (T : E ≃ₜ E) (Q : ProbabilityMeasure X)
    (raw : ℕ → ArmLabels → X × FiniteMeasure E) (mr : ∀ n, Measurable (raw n))
    (area : X → FiniteMeasure E) (ma : Measurable (fun x => (x,area x)))
    (joint : Tendsto (fun n => ProbabilityMeasure.map (⟨shortcutUniformProduct,inferInstance⟩ : ProbabilityMeasure ArmLabels) (raw n))
       atTop (𝓝 (Q.map (fun x => (x,area x)))))
    {R : ℕ→ℝ} (rp : ∀ n, 0<R n) (grow : Tendsto R atTop atTop)
    {b : ℝ} (bp : 0<b) (c : EuclideanSpace ℝ (Fin 2)) {p k : ℝ} (kp : 0<k)
    (positive : ∀ r : ℝ, 0<r → 0<gpsAreaBox r)
    (box : Tendsto (fun r : ℝ => r^p*gpsAreaBox r) atTop (𝓝 k))
    (actual : ∀ n v, (raw n v).2 = (rawAnnulusMass (R n) b c
       (originalGPSCount (rp n) (positive _ (rp n))) (shortcutThresholdConfig critical v)).map T.symm)
    (C : Set E) (mc : MeasurableSet C) (compact : IsCompact (frontier C))
    (null : (volume : Measure E) (frontier C) = 0) :
    let P := (⟨shortcutUniformProduct,inferInstance⟩ : ProbabilityMeasure ArmLabels)
    let cell := T ⁻¹' C
    Tendsto (fun n => ProbabilityMeasure.map P (fun v => ((raw n v).1,((raw n v).2 : Measure E).real cell))) atTop
      (𝓝 (Q.map (fun x => (x,(area x : Measure E).real cell)))) := by
  apply dominated_annulus_read_no_covariance T Q raw mr area ma joint rp grow bp c kp positive box _ C mc compact null
  intro n v φ
  rw [actual,finite_map_inverse]

#print axioms original_annulus_read_no_covariance
end KiwiLean.R404.Triangular.RecordCross
end
