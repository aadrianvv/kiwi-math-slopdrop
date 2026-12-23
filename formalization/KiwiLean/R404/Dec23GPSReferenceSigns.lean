import KiwiLean.R404.Dec23GPSPhysicalDilation
import KiwiLean.R404.Dec23GPSPowerRate

/-! All nonzero times from *two fixed reference laws*. This reduction
uses exact spatial dilation of the original tiles before taking any
limit. There is deliberately no assertion that the two reference limits,
or stability at time zero, follow from compactness. -/
noncomputable section
open Real MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal Topology
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSMarks

def ReferenceLaw (v : ProbabilityMeasure State) (σ : ℝ) :=
  ∀ (R : ℕ → ℝ) (rp : ∀ n, 0<R n), Tendsto R atTop atTop → Tendsto (fun n =>
    meshStateLaw (⟨R n,rp n⟩,biasAt (powerRate (R n)) (powerRate_pos (rp n)).le σ)) atTop (𝓝 v)

theorem moving_from_reference {t : ℝ} (ht : t≠0) {v : ProbabilityMeasure State} (weak : ReferenceLaw v (signTime t))
    {R ts : ℕ → ℝ} (rp : ∀ n, 0<R n) (infty : Tendsto R atTop atTop) (time : Tendsto ts atTop (𝓝 t)) :
    Tendsto (fun n => meshStateLaw (⟨R n,rp n⟩,biasAt (powerRate (R n)) (powerRate_pos (rp n)).le (ts n))) atTop
      (𝓝 (v.map (dilate (spaceFactor t)))) := by
  let c n := spaceFactor (ts n)
  have hc := spaceFactor_tendsto ht time
  have inf := (continuous_subtype_val.continuousAt.tendsto.comp hc).pos_mul_atTop (spaceFactor t).property infty
  apply weak_law_dilate hc rp
  refine (weak (fun n => (c n).val*R n) (fun n => mul_pos (c n).property (rp n)) inf).congr' ?_
  filter_upwards [signTime_eventually ht time] with n hn
  rw [← hn.2,bias_rescale hn.1 (rp n)]

theorem arbitrary_bias_from_reference {t : ℝ} (ht : t≠0) {v : ProbabilityMeasure State}
    (weak : ReferenceLaw v (signTime t)) {R : ℕ → ℝ} (rp : ∀ n, 0<R n) (infty : Tendsto R atTop atTop)
    (p : ℕ → Bias) (interior : ∀ᶠ n in atTop, (p n).val ∈ Ioo (0:ℝ) 1)
    (time : Tendsto (fun n => timeOfBias (powerRate (R n)) (p n).val) atTop (𝓝 t)) :
    Tendsto (fun n => meshStateLaw (⟨R n,rp n⟩,p n)) atTop (𝓝 (v.map (dilate (spaceFactor t)))) := by
  refine (moving_from_reference ht weak rp infty time).congr' ?_
  filter_upwards [interior] with n hn
  rw [biasAt_timeOfBias (powerRate_pos (rp n)) (p n) hn]

#print axioms moving_from_reference
#print axioms arbitrary_bias_from_reference
end KiwiLean.R404.Triangular.GPSPlane
