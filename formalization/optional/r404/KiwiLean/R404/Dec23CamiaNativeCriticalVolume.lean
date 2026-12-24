import KiwiLean.R404.Dec23CamiaPhysicalCriticalAmplitude
import KiwiLean.R398.SharpOneArm

/-! The precise critical conclusion with just Camia Theorem 1.1 at its
literal ordinary Euclidean-mesh connectivity statement. The named R398
one-arm law here is the original actual native artifact, not an extra
choice of a slowly varying factor. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real KiwiLean.R398.Arm
open scoped Topology

theorem critical_volumes_of_camia_only (raw:CamiaPlaneConnectionLaw):
    ∃cV:ℝ,0<cV ∧
      Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n) atTop (𝓝 cV) ∧
      Tendsto (fun n:ℕ=>(n:ℝ)^(96/91:ℝ)*fullVolumeMass critical n) atTop (𝓝 ((5/91:ℝ)*cV)):=by
  obtain ⟨η,c,d,hη,hc,_,_,one,_⟩:=KiwiLean.R398.sharpOneArm
  exact critical_volumes_from_published_connections hc (one.limit (lt_min hη zero_lt_one)) raw

#print axioms critical_volumes_of_camia_only
end KiwiLean.R404.Triangular.RecordCross
end
