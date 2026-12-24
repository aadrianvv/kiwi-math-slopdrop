import KiwiLean.R404.Dec24GPSOriginalCellContinuity

/-! GPS Section 4.1 (arXiv:1008.1378, p. 40) defines the inner face as the
bounded component of the complement of the annulus. Centres on its inner
circle are excluded. We use exactly that open microscopic convention and
dominate it by the closed-disk first moment, without presupposing equality
of these two random measures. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open KiwiLean.R404.Triangular.AreaAmplitude KiwiLean.R404.UnmarkedArea
open KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile
open scoped ENNReal NNReal Topology BoundedContinuousFunction Classical BigOperators
local notation "E" => ℝ × ℝ

def gpsOpenAreaSites (R b : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (w : Config) : Finset Site :=
  ((areaBoard R b c).filter (fun z => occupiedCircleGate (R • asComplex c) (R*b) w z)).filter
    (fun z => dist (center z) (R • asComplex c) < R*b/4)

theorem mem_gpsOpenAreaSites (R b : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (w : Config) (z : Site) :
    z ∈ gpsOpenAreaSites R b c w ↔
      dist (center z) (R • asComplex c) < R*b/4 ∧ occupiedCircleGate (R • asComplex c) (R*b) w z := by
  simp only [gpsOpenAreaSites,areaBoard,Finset.mem_filter,Set.Finite.mem_toFinset,circleReadBoard,
    Set.mem_ofPred_eq,sub_add_cancel]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.le,h.2⟩,h.1⟩⟩

def gpsOpenAnnulusMass (R b : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (a : ℝ≥0) (w : Config) :
    FiniteMeasure E := areaClusterMeasure R a (gpsOpenAreaSites R b c w)

theorem open_area_test_domination (R b : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (a : ℝ≥0)
    (w : Config) (φ : E →ᵇ ℝ≥0) :
    (gpsOpenAnnulusMass R b c a w).testAgainstNN φ ≤ (rawAnnulusMass R b c a w).testAgainstNN φ := by
  rw [gpsOpenAnnulusMass,rawAnnulusMass,areaClusterMeasure_eval,areaClusterMeasure_eval]
  apply mul_le_mul_of_nonneg_left _ (show (0:ℝ≥0) ≤ a from bot_le)
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro z _ _
  exact bot_le

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
local instance sourceBorelP : MeasurableSpace (X × FiniteMeasure E) := borel _
local instance sourceBorelP' : BorelSpace (X × FiniteMeasure E) := ⟨rfl⟩

def originalOpenRecord (T : E ≃ₜ E) (state : ArmLabels → X) (R b : ℝ)
    (c : EuclideanSpace ℝ (Fin 2)) (a : ℝ≥0) (v : ArmLabels) : X × FiniteMeasure E :=
  (state v,(gpsOpenAnnulusMass R b c a (shortcutThresholdConfig critical v)).map T.symm)

theorem measurable_originalOpenRecord (T : E ≃ₜ E) (state : ArmLabels → X) (ms : Measurable state)
    (R b : ℝ) (c : EuclideanSpace ℝ (Fin 2)) (a : ℝ≥0) :
    Measurable (originalOpenRecord T state R b c a) := by
  let V (v : ArmLabels) := gpsOpenAreaSites R b c (shortcutThresholdConfig critical v)
  have hits (z : Site) : MeasurableSet {v | z ∈ V v} := by
    let o := R • asComplex c
    let U := {s : Site | ∃ w∈tile s, dist w o=R*b}
    have cog : MeasurableSet {v : ArmLabels | occupiedCircleGate o (R*b) (shortcutThresholdConfig critical v) z} := by
      have gates : {w : Config | occupiedCircleGate o (R*b) w z} =
          ⋃ y : U, {w | Walk (openSites w) z y.val} := by
        ext w
        simp only [mem_ofPred_eq,mem_iUnion,occupiedCircleGate]
        exact ⟨fun ⟨y,h,g⟩ => ⟨⟨y,g⟩,h⟩,fun ⟨y,h⟩ => ⟨y.val,h,y.property⟩⟩
      have M : MeasurableSet {w : Config | occupiedCircleGate o (R*b) w z} := by
        rw [gates]
        exact MeasurableSet.iUnion (fun y : U => measurableSet_walk
          (fun x => (measurableSet_singleton true).preimage (measurable_pi_apply x)) z y.val)
      exact M.preimage (measurePreserving_shortcutThresholdConfig critical).measurable
    change MeasurableSet {v | z ∈ gpsOpenAreaSites R b c (shortcutThresholdConfig critical v)}
    simp only [mem_gpsOpenAreaSites]
    exact (MeasurableSet.const (dist (center z) o < R*b/4)).inter cog
  exact original_state_and_atomic_area_measurable state ms V hits
    (fun D => (areaClusterMeasure R a D).map T.symm)

/-- Exactly the ordinary single-annulus weak limit with *open* inner face
implies the joint true-state and actual cell readout, even through the
annulus centre. No finite-area covariance or signed area assumption. -/
theorem actual_open_gps_cell [SecondCountableTopology X] (T : E ≃ₜ E) (Q : ProbabilityMeasure X)
    (state : ℕ → ArmLabels → X) (ms : ∀ n, Measurable (state n))
    (area : X → FiniteMeasure E) (ma : Measurable (fun x => (x,area x)))
    {R : ℕ → ℝ} (rp : ∀ n, 0<R n) (grow : Tendsto R atTop atTop)
    {b : ℝ} (bp : 0<b) (c : EuclideanSpace ℝ (Fin 2)) {p k : ℝ} (kp : 0<k)
    (positive : ∀ r : ℝ, 0<r → 0<gpsAreaBox r)
    (box : Tendsto (fun r : ℝ => r^p*gpsAreaBox r) atTop (𝓝 k))
    (joint : Tendsto (fun n => ProbabilityMeasure.map (⟨shortcutUniformProduct,inferInstance⟩ : ProbabilityMeasure ArmLabels)
       (originalOpenRecord T (state n) (R n) b c (originalGPSCount (rp n) (positive _ (rp n))))) atTop
       (𝓝 (Q.map (fun x => (x,area x)))))
    (C : Set E) (mc : MeasurableSet C) (compact : IsCompact (frontier C))
    (null : (volume : Measure E) (frontier C) = 0) :
    let a n := originalGPSCount (rp n) (positive _ (rp n))
    Tendsto (fun n => ProbabilityMeasure.map (⟨shortcutUniformProduct,inferInstance⟩ : ProbabilityMeasure ArmLabels)
      (fun v => (state n v, ((originalOpenRecord T (state n) (R n) b c (a n) v).2 : Measure E).real (T ⁻¹' C))))
      atTop (𝓝 (Q.map (fun x => (x,(area x : Measure E).real (T ⁻¹' C))))) := by
  apply dominated_annulus_read_no_covariance T Q
    (fun n => originalOpenRecord T (state n) (R n) b c (originalGPSCount (rp n) (positive _ (rp n))))
    (fun n => measurable_originalOpenRecord T (state n) (ms n) _ _ _ _)
    area ma joint rp grow bp c kp positive box _ C mc compact null
  intro n v φ
  change (((gpsOpenAnnulusMass _ _ _ _ _).map T.symm).map T).testAgainstNN _ ≤ _
  rw [finite_map_inverse]
  exact open_area_test_domination _ _ _ _ _ _

#print axioms actual_open_gps_cell
end KiwiLean.R404.Triangular.RecordCross
end
