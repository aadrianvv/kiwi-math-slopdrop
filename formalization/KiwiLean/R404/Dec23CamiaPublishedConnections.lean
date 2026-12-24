import KiwiLean.R404.Dec23CamiaWholePlane
import KiwiLean.R404.TriangularSpatialRounding

/-! Mapping the literal Euclidean mesh formulation of Camia Theorem 1.1
(arXiv:2203.08167) into our lattice-floor formulation. In particular we
do NOT ask the publication for tail convergence or for dependence on a
nearcritical parameter. Every trajectory in the event is in the plane. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory Function KiwiLean.R398.Arm
open scoped ENNReal Topology

def camiaConnected (j:ℕ) (u:Fin (j+2)→Site):Set Config:=
  {ω|∀i,Walk (openSites ω) (u 0) (u i)}

theorem camiaConnected_at_origin (j:ℕ) (u:Fin (j+2)→Site) (o:u 0=0):
    camiaConnected j u=jointOrigin u:=by
  ext ω
  simp only [camiaConnected,jointOrigin,mem_ofPred_eq,o,mem_originCluster_iff_walk]

/-- The probability in the numerator involves no prescribed base site: all
of the freely moving sites belong to one open cluster. Normalization uses
the actual hexagon area reaching the unit circle at mesh η. -/
def CamiaPlaneConnectionLaw:Prop:=∀j:ℕ,∀z:Fin (j+2)→PhysicalPlane,Injective z→
  ∃P:ℝ,0<P ∧ ∀(u:ℝ→Fin (j+2)→Site),
    (∀i,Tendsto (fun η:ℝ=>η • equilateral (u η i)) (𝓝[>]0) (𝓝 (z i)))→
    Tendsto (fun η:ℝ=>(siteLaw critical).real (camiaConnected j (u η))/
      ((siteLaw critical).real (camiaCircleArm η⁻¹))^(j+2)) (𝓝[>]0) (𝓝 P)

theorem camia_whole_plane_of_published (law:CamiaPlaneConnectionLaw):CamiaWholePlaneMultipoints:=by
  intro m mp y inj
  cases m with
  | zero => omega
  | succ j =>
    let w:Fin (j+2)→ℝ×ℝ:=Fin.cons 0 y
    let z:=equilateralCoordinates ∘ w
    let u:=fun η:ℝ=>fun i:Fin (j+2)=>latticeFloorSite η⁻¹ (w i)
    obtain ⟨P,_,C⟩:=law j z (equilateralCoordinates_injective.comp inj)
    have cv (i:Fin (j+2)):Tendsto (fun η:ℝ=>η • equilateral (u η i)) (𝓝[>]0) (𝓝 (z i)):=by
      simpa only [u,z,Function.comp_def,scaledEquilateral,inv_inv] using
        (tendsto_scaledEquilateral_floor (w i)).comp (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
    refine ⟨P,((C u cv).comp (tendsto_inv_atTop_nhdsGT_zero (𝕜:=ℝ))).congr ?_⟩
    intro R
    have eq: u R⁻¹=Fin.cons 0 (fun i=>latticeFloorSite R (y i)):=by
      funext i
      refine Fin.cases ?_ (fun _=>?_) i
      · simp [w,u,latticeFloorSite_zero]
      · simp [w,u]
    have zero:u R⁻¹ 0=0:=by simp [w,u,latticeFloorSite_zero]
    change (siteLaw critical).real (camiaConnected j (u R⁻¹))/((siteLaw critical).real (camiaCircleArm (R⁻¹)⁻¹))^_=_
    rw [camiaConnected_at_origin j _ zero,eq,inv_inv]
    rfl

#print axioms camia_whole_plane_of_published
end KiwiLean.R404.Triangular.RecordCross
end
