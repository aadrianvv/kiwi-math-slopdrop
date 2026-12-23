import KiwiLean.R404.Dec23CamiaRealTail
import KiwiLean.R404.Dec23PositiveTrueTailLimit
import KiwiLean.R404.Dec23SmoothTrueTailLimit
/-! Full finite-volume and point-mass critical amplitude. The soft-limit construction uses only the ordinary Camia multipoints; positivity and local smoothing are then attached from the independently proved true Bernoulli estimates. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem critical_amplitudes_from_camia {c:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (raw:CamiaWholePlaneMultipoints):
    ∃cV:ℝ,0<cV ∧
      Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n) atTop (𝓝 cV) ∧
      Tendsto (fun n:ℕ=>(n:ℝ)^(96/91:ℝ)*fullVolumeMass critical n) atTop (𝓝 ((5/91:ℝ)*cV)):=
  (critical_tail_from_ordinary_multipoints hc disk raw).elim
    (fun cV V=>⟨cV,positive_true_critical_tail_limit hc disk V,V,point_mass_of_true_critical_tail_limit hc disk V⟩)

#print axioms critical_amplitudes_from_camia
end KiwiLean.R404.Triangular.RecordCross
end
