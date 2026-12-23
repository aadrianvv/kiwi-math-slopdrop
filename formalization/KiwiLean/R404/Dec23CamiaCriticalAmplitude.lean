import KiwiLean.R404.Dec23CamiaSoftAperture
import KiwiLean.R404.Dec23CamiaProbeLimitReduction

/-! Strict physical critical tail and atom amplitudes from the published ordinary whole-plane Camia multipoints and one-arm disk amplitude; no limiting volume/area hypothesis. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

theorem critical_amplitudes_from_camia {c:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (raw:CamiaWholePlaneMultipoints):
    ∃cV:ℝ,0<cV ∧
      Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n) atTop (𝓝 cV) ∧
      Tendsto (fun n:ℕ=>(n:ℝ)^(96/91:ℝ)*fullVolumeMass critical n) atTop (𝓝 ((5/91:ℝ)*cV)):=
  critical_amplitudes_of_clippedProbeLimits hc disk (camia_clippedProbe_limit hc disk raw)

#print axioms critical_amplitudes_from_camia
end KiwiLean.R404.Triangular.RecordCross
end
