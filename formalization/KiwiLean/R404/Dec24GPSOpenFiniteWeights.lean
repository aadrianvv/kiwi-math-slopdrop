import KiwiLean.R404.Dec24GPSOpenFaceInside
import KiwiLean.R404.Dec24GPSFixedFootprint
import KiwiLean.R404.Dec24GPSNamedCell
import KiwiLean.R404.Dec24ActualGPSWeightFields

/-! The finite collection of both old occupation fields is calibrated using
the literal GPS Theorem 5.1 open-inner-face law, individually at each deck
centre, no rotation and no signed-area or joint-annuli assumption. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross.SignedAreaStencil
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal KiwiLean.R404.UnmarkedArea
open KiwiLean.R404.Triangular.AreaAmplitude
open scoped ENNReal NNReal Topology

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
local instance sourceBorelP : MeasurableSpace (X × FiniteMeasure (ℝ × ℝ)) := borel _
local instance sourceBorelP' : BorelSpace (X × FiniteMeasure (ℝ × ℝ)) := ⟨rfl⟩

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- On every admissible deck tile, the open-face area's value is exactly
the closed-face weight used in the original finite volume diagram. -/
theorem read_open_annulus (S : SignedAreaStencil) (state : ArmLabels → X)
    {R den : ℝ} (rp : 0<R) (dp : 0<den) (hp : 0<S.spacing)
    (margin : 2*S.spacing < (2*S.armScale/3)/4) (j : S.V × Bool) (v : ArmLabels) :
    (((originalOpenRecord planarAxial state R (2*S.armScale/3) (S.cs j.1)
       (originalGPSCount rp dp) v).2 : FiniteMeasure _) : Measure (ℝ×ℝ)).real
       (S.recordedCell j) = S.singleAreaCellValue rp dp j v := by
  let D := fixedGpsTile (if j.2 then S.rootScale else S.outerScale) S.spacing j.1
  let b := 2*S.armScale/3
  let a := originalGPSCount rp dp
  let A := gpsOpenAnnulusMass R b (S.cs j.1) a (shortcutThresholdConfig critical v)
  have mD : MeasurableSet D := measurable_fixedGpsTile _ _ _
  have E : planarAxial.symm ⁻¹' (planarAxial ⁻¹' D) = D := by ext z; simp
  change (((A.map planarAxial.symm : FiniteMeasure _) : Measure (ℝ×ℝ)) (planarAxial ⁻¹' D)).toReal = _
  rw [A.map_apply' planarAxial.symm.continuous.measurable.aemeasurable (mD.preimage planarAxial.continuous.measurable),E]
  exact open_annulus_reads_actual_fixed_cell _ hp rp margin j.1 a _

theorem single_cells_from_exact_open_annuli [SecondCountableTopology X] (S : SignedAreaStencil)
    (state : ℕ → ArmLabels → X) (ms : ∀ n, Measurable (state n)) (Q : ProbabilityMeasure X)
    {R : ℕ→ℝ} (rp : ∀ n, 0<R n) (grow : Tendsto R atTop atTop)
    {p a : ℝ} (ap : 0<a) (positive : ∀ r : ℝ, 0<r → 0<gpsAreaBox r)
    (box : Tendsto (fun r : ℝ => r^p*gpsAreaBox r) atTop (𝓝 a))
    (arm : 0<S.armScale) (hp : 0<S.spacing) (margin : 2*S.spacing<(2*S.armScale/3)/4)
    (area : S.V → X → FiniteMeasure (ℝ × ℝ)) (ma : ∀ i, Measurable (fun x => (x,area i x)))
    (native : ∀ i, Tendsto (fun n => physicalLabels.map (originalOpenRecord planarAxial
      (state n) (R n) (2*S.armScale/3) (S.cs i) (originalGPSCount (rp n) (positive _ (rp n)))))
      atTop (𝓝 (Q.map (fun x => (x,area i x))))) :
    ∀ j : S.V × Bool, Tendsto (fun n => physicalLabels.map (fun v =>
      (state n v,S.singleAreaCellValue (rp n) (positive _ (rp n)) j v))) atTop
      (𝓝 (Q.map (fun x => (x,(area j.1 x : Measure (ℝ × ℝ)).real (S.recordedCell j))))) := by
  intro j
  let C := fixedGpsTile (if j.2 then S.rootScale else S.outerScale) S.spacing j.1
  obtain ⟨K,N⟩ := fixedGpsTile_frontier_ordinary (if j.2 then S.rootScale else S.outerScale) hp j.1
  have B : 0<2*S.armScale/3 := by positivity
  have H := actual_open_gps_cell planarAxial Q state ms (area j.1) (ma j.1) rp grow B (S.cs j.1)
    ap positive box (native j.1) C (measurable_fixedGpsTile _ _ _) K N
  apply H.congr
  intro n
  apply congrArg (fun f => physicalLabels.map f)
  funext v
  exact Prod.ext rfl (S.read_open_annulus (state n) (rp n) (positive _ (rp n)) hp margin j v)

#print axioms single_cells_from_exact_open_annuli
end KiwiLean.R404.Triangular.RecordCross.SignedAreaStencil
end
