import KiwiLean.R404.Dec23CamiaCriticalAmplitude
import KiwiLean.R404.Dec23CamiaPublishedConnections
/-! Honest public-theorem interface for the actual critical coefficient.
The literal two inputs contain neither of the volume limits in the output. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem critical_volumes_from_published_connections {c:ℝ} (hc:0<c)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c)) (raw:CamiaPlaneConnectionLaw):
    ∃cV:ℝ,0<cV ∧
      Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n) atTop (𝓝 cV) ∧
      Tendsto (fun n:ℕ=>(n:ℝ)^(96/91:ℝ)*fullVolumeMass critical n) atTop (𝓝 ((5/91:ℝ)*cV)):=
  critical_amplitudes_from_camia hc disk (camia_whole_plane_of_published raw)

#print axioms critical_volumes_from_published_connections
end KiwiLean.R404.Triangular.RecordCross
end
