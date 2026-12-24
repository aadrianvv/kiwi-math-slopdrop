import KiwiLean.R404.Dec24GPSRimEnvelope
import KiwiLean.R404.Dec24GPSAreaRatio

/-! Relative square-normalized error for a moving literal GPS particle. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm AreaAmplitude
open KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile
open scoped ENNReal Topology BigOperators Classical

theorem moving_rim_loss_at_gps_scale {c η b : ℝ} (cp : 0<c) (ep : 0<η) (sup : UniformPrefactor c η)
    (bp : 0<b) {d a : ℝ} (dp : 0<d) (box : Tendsto (fun r : ℝ=>r^a*gpsAreaBox r) atTop (𝓝 d))
    (positive : ∀r :ℝ,0<r→0<gpsAreaBox r)
    (R : ℕ→ℝ) (o : ℕ→ℂ) (q z : ℕ→Site) (grow : Tendsto R atTop atTop)
    (large : ∀j,32≤R j*b) (round : ∀j,dist (center (q j)) (o j)≤1)
    (central : ∀j,dist (center (z j)) (o j)≤R j*b/4) :
    Tendsto (fun j => (siteLaw critical).real (physicalRimLoss (o j) (R j*b) (q j) (z j)) /
      gpsAreaBox (R j)) atTop (𝓝 0) := by
  let μ:=siteLaw critical
  let F:=fun j=>μ.real (physicalRimLoss (o j) (R j*b) (q j) (z j))
  let I:=fun j=>μ.real {ω | z j ∈ wired (gpsCenterDisk (center (q j)) (R j*b-3)) ω}
  have gr : Tendsto (fun j=>R j*b) atTop atTop := by simpa only [mul_comm b] using grow.const_mul_atTop bp
  have loss : Tendsto (fun j=>F j / I j) atTop (𝓝 0) :=
    actual_circle_rim_mismatch cp ep sup (fun j=>R j*b) o q z gr large round central
  obtain ⟨K,Kp,env⟩:=disk_to_original_area_eventually_bounded dp box positive bp
  have lim : Tendsto (fun j=>F j / I j * K) atTop (𝓝 0) := by simpa only [zero_mul] using loss.mul_const K
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards [grow.eventually_gt_atTop 0] with j j0
    exact div_nonneg measureReal_nonneg (positive _ j0).le
  · filter_upwards [grow.eventually_gt_atTop 0,grow.eventually env] with j j0 jE
    have low: I j ≤ K*gpsAreaBox (R j) := (uniform_wired_le (large j) (round j) (central j)).trans jE
    by_cases zero : I j=0
    · have hU : physicalRimLoss (o j) (R j*b) (q j) (z j) ⊆
          {ω | z j∈wired (gpsCenterDisk (center (q j)) (R j*b-3)) ω} := by
        intro w h
        have v := (actual_gate_wired_sandwich (o j) (R j*b) w ((central j).trans (by linarith only [large j]))).2 h.1
        apply wire_antitone_sites (V:=gpsCenterDisk (o j) (R j*b-2)) _ w v
        intro x hx
        have bnd : dist (center x) (center (q j))≤R j*b-3 := hx
        change dist (center x) (o j)≤R j*b-2
        linarith only [dist_triangle (center x) (center (q j)) (o j),bnd,round j]
      have f0 : F j=0 := le_antisymm ((measureReal_mono hU).trans zero.le) measureReal_nonneg
      change F j /gpsAreaBox (R j) ≤ F j/I j*K
      simp only [f0,zero_div,zero_mul,le_refl]
    · have hI : 0<I j := lt_of_le_of_ne measureReal_nonneg (Ne.symm zero)
      change F j/gpsAreaBox (R j) ≤ F j/I j*K
      apply (div_le_iff₀ (positive _ j0)).mpr
      calc F j = F j / I j * I j := (div_mul_cancel₀ _ zero).symm
           _ ≤ F j / I j * (K * gpsAreaBox (R j)) :=
             mul_le_mul_of_nonneg_left low (div_nonneg measureReal_nonneg hI.le)
           _ = _ := by ring


#print axioms moving_rim_loss_at_gps_scale
end KiwiLean.R404.Triangular.RecordCross
end

