import KiwiLean.P5e.RestartLimit

namespace KiwiLean.P5e.Restart
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology

noncomputable section
set_option maxHeartbeats 1000000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD 2} {B : ProbabilityMeasure Piece} {N : ℕ}

theorem scale_continuousAt {r : ℝ≥0} (hr : 0 < r) (x : Path) :
    ContinuousAt (fun s => scale s x) r := by
  let f (s : ℝ≥0) : Path :=
    ⟨fun t => x (s*t), by
      have hh : Continuous (fun t : ℝ≥0 => s*t) :=
        (show Continuous (fun _ : ℝ≥0 => s) from continuous_const).mul continuous_id
      exact x.continuous.comp hh⟩
  have hf : Continuous f := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact x.continuous.comp (continuous_fst.mul continuous_snd)
  have hc : Continuous (fun t : ℝ≥0 => √(t:ℝ)) :=
    Real.continuous_sqrt.comp continuous_subtype_val
  have hp : √(r:ℝ) ≠ 0 := by positivity
  change ContinuousAt ((fun t : ℝ≥0 => (√(t:ℝ))⁻¹) • f) r
  exact (hc.continuousAt.inv₀ hp).smul hf.continuousAt

theorem scale_map (hB : BrownianMesh X μ B) {r : ℝ≥0} (hr : 0 < r) :
    (Law B).map (scale r) = Law B := by
  refine map_limit (g := fun n => scale (roundUp n r)) (scale_meas _)
    (fun _ => scale_meas _) ?_ (fun x => (scale_continuousAt hr x).tendsto.comp
      (roundUp_lim r))
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact scale_ratio hB (Nat.ceil_pos.mpr (by positivity)) hn

def normWindow (r : ℝ≥0) (x : Path) : Piece where
  toFun t := scale r x (time t)
  continuous_toFun := (scale r x).continuous.comp time_continuous

theorem normWindow_apply (r : ℝ≥0) (x : Path) (t : ↥unitInterval) :
    normWindow r x t = (√(r:ℝ))⁻¹ • x (r*time t) := rfl

theorem normWindow_meas (r : ℝ≥0) : Measurable (normWindow r) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (continuous_eval_const (time t)).measurable.comp (scale_meas r)

theorem unit_map (hB : BrownianMesh X μ B) :
    (Law B).map (normWindow 1) = (B : Measure Piece) := by
  have he : normWindow 1 ∘ stitch =ᵐ[tapes B] fun w => w 0 := by
    have hu : ∀ᵐ w ∂tapes B, w 0 0 = 0 :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => (B : Measure Piece)) 0).quasiMeasurePreserving.ae
        hB.start
    filter_upwards [hu] with w hw
    apply ContinuousMap.ext
    intro t
    change scale 1 (stitch w) (time t) = w 0 t
    have hs := stitch_cell w 0 t
    simpa [hw] using hs
  rw [Law,Measure.map_map (normWindow_meas _) stitch_meas,Measure.map_congr he,tapes,
    Measure.infinitePi_map_eval]

theorem normWindow_law (hB : BrownianMesh X μ B) {r : ℝ≥0} (hr : 0 < r) :
    HasLaw (normWindow r) (B : Measure Piece) (Law B) := by
  refine ⟨(normWindow_meas _).aemeasurable,?_⟩
  have he : normWindow r = normWindow 1 ∘ scale r := by
    funext x
    apply ContinuousMap.ext
    intro t
    change scale r x (time t) = scale 1 (scale r x) (time t)
    rw [scale_one]
  rw [he,← Measure.map_map (normWindow_meas _) (scale_meas _),scale_map hB hr,unit_map hB]

#print axioms normWindow_law

end
end KiwiLean.P5e.Restart
