import KiwiLean.R404.Dec24GPSWiredFieldTransfer
import KiwiLean.R404.Dec24GPSRank16Provider
import KiwiLean.R404.Dec24GPSRelativeOccupation
import KiwiLean.R404.Dec24GPSMicroscopicFirstMoment

/-! On the very same iid uniform labels, the original GPS hex-circle
occupation and a single rounded wired disk proxy differ by o(1) in L¹
at the original GPS normalization. The tests and all finite sets of
sites may move with the mesh. Only the R398 one-arm theorem is used. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal AreaAmplitude
open KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile KiwiLean.R404.GPSOccupation
open scoped ENNReal Topology BigOperators Classical

def microscopicWiredRead (U : Set Site) (W : Finset Site) (f : Site→ℝ) (v : ArmLabels) : ℝ :=
  ∑ z∈W, {u | z∈wired U (shortcutThresholdConfig critical u)}.indicator (fun _=>f z) v

private theorem rim_measurable {o : ℂ} {r : ℝ} (q z : Site) (central : dist (center z) o≤r) :
    MeasurableSet (physicalRimLoss o r q z) := by
  let A:= {w : Config | occupiedCircleGate o r w z}
  let U:=gpsCenterDisk (center q) (r+3)
  have f : U.Finite := (finite_circleReadBoard (center q) (r+3)).subset (by
    intro x h
    change dist (center x) (center q)≤r+3 at h
    change dist (center x) (center q)≤r+3+1
    linarith)
  have m : Measurable (fun w : Config=>decide (w∈A)) :=
    finite_local_measurable (finite_circleReadBoard o r) (fun w v he =>
      decide_eq_decide.mpr (circle_gate_finite_spins o r central he))
  have MA : MeasurableSet A := by
    have H : A = (fun w : Config=>decide (w∈A)) ⁻¹' {true} := by ext w; simp
    rw [H]
    exact (measurableSet_singleton true).preimage m
  have MB : MeasurableSet {w : Config | z∈wired U w} := by
    simpa only [occupiedSites,mem_singleton_iff,forall_eq] using occupiedSites_measurable f {z}
  exact MA.diff MB

theorem physical_rim_l1_exact {o : ℂ} {r : ℝ} {q : Site} (round : dist (center q) o≤1)
    (W : Finset Site) (central : ∀z∈W,dist (center z) o≤r) (f : Site→ℝ) (nn : ∀z∈W,0≤f z) :
    (∫v, |microscopicGPSRead o r W f v-
      microscopicWiredRead (gpsCenterDisk (center q) (r+3)) W f v| ∂shortcutUniformProduct)
      = ∑ z∈W, f z*(siteLaw critical).real (physicalRimLoss o r q z) := by
  let U:=gpsCenterDisk (center q) (r+3)
  let τ:=shortcutThresholdConfig critical
  let E := fun z=>τ ⁻¹' physicalRimLoss o r q z
  have sub : gpsCenterDisk o (r+2) ⊆ U := by
    intro x hx
    change dist (center x) o ≤r+2 at hx
    change dist (center x) (center q)≤r+3
    have t:=dist_triangle (center x) o (center q)
    rw [dist_comm o (center q)] at t
    linarith only [hx,t,round]
  have mm z (h : z∈W) : MeasurableSet (E z) :=
    (rim_measurable q z (central z h)).preimage (measurePreserving_shortcutThresholdConfig critical).measurable
  have eq (v : ArmLabels) : |microscopicGPSRead o r W f v-microscopicWiredRead U W f v|=
      ∑ z∈W,(E z).indicator (fun _=>f z) v := by
    have d : microscopicGPSRead o r W f v-microscopicWiredRead U W f v=
        ∑ z∈W,(E z).indicator (fun _=>f z) v := by
      unfold microscopicGPSRead microscopicWiredRead
      rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro z hz
      have inc : z∈wired U (τ v) → occupiedCircleGate o r (τ v) z := fun h =>
        (actual_gate_wired_sandwich o r (τ v) (central z hz)).1 (wire_antitone_sites sub (τ v) h)
      by_cases hw : z∈wired U (τ v)
      · have ha:=inc hw
        simp [E,U,physicalRimLoss,indicator_apply,τ] at hw ha ⊢
        simp [hw,ha]
      · by_cases ha : occupiedCircleGate o r (τ v) z <;> simp [E,U,physicalRimLoss,Set.indicator_apply,τ] at hw ha ⊢ <;> simp [hw,ha]
    rw [d,abs_of_nonneg (Finset.sum_nonneg (fun z hz=>by
      by_cases t:v∈E z <;> simp [t,nn z hz]))]
  change (∫v, |microscopicGPSRead o r W f v-microscopicWiredRead U W f v| ∂_) = _
  simp_rw [eq]
  rw [integral_finsetSum W (fun z h=>(integrable_const _).indicator (mm z h))]
  apply Finset.sum_congr rfl
  intro z h
  rw [integral_indicator (mm z h),setIntegral_const,smul_eq_mul,mul_comm]
  exact congrArg (fun t:ℝ=>f z*t) ((measurePreserving_shortcutThresholdConfig critical).measureReal_preimage
    (rim_measurable q z (central z h)).nullMeasurableSet)

theorem normalized_circle_wired_L1 {c η b : ℝ} (cp : 0<c) (ep : 0<η) (sup : UniformPrefactor c η)
    (bp : 0<b) (R : ℕ→ℝ) (o : ℕ→ℂ) (q : ℕ→Site) (grow : Tendsto R atTop atTop)
    (large : ∀j,32≤R j*b) (round : ∀j,dist (center (q j)) (o j)≤1)
    (W : ℕ→Finset Site) (central : ∀j,∀z∈W j,dist (center z) (o j)≤R j*b/4)
    (f : ℕ→Site→ℝ) (nn : ∀j,∀z∈W j,0≤f j z) {M : ℝ}
    (mass : ∀j,(∑ z∈W j,f j z)/(R j)^2≤M) :
    Tendsto (fun j=>(∫v, |microscopicGPSRead (o j) (R j*b) (W j) (f j) v-
      microscopicWiredRead (gpsCenterDisk (center (q j)) (R j*b+3)) (W j) (f j) v| ∂shortcutUniformProduct) /
      ((R j)^2*gpsAreaBox (R j))) atTop (𝓝 0) := by
  obtain ⟨dp,pos,am⟩:=square_amplitude_from_uniform cp ep sup
  apply (whole_field_rounding_price cp ep sup bp dp am pos R o q grow large round W central f nn mass).congr
  intro j
  rw [physical_rim_l1_exact (round j) (W j) (fun z h=>(central j z h).trans (by linarith only [large j])) (f j) (nn j)]

#print axioms normalized_circle_wired_L1
end KiwiLean.R404.Triangular.RecordCross
end
