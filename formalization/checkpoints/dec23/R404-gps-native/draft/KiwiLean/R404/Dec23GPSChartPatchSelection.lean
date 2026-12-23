import KiwiLean.R404.Dec23GPSFixedPatchCover
import KiwiLean.R404.Dec23GPSLocalTileFacts
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Regular local charts for an arbitrary Jordan quad, without declaring
the quad boundary to have zero pivotal measure. The finite patches are
fixed axial *rectangles*. An arbitrary physical compact shape only chooses
which of these rectangles to use, once, before the state is sampled. -/
noncomputable section
open Real Set Metric Function
open scoped Classical
namespace KiwiLean.R404.Triangular.GPSNetwork.Grid
open GPSPlane

def layout : (ℝ×ℝ)→L[ℝ] GPSPlane.Plane :=
  LinearMap.toContinuousLinearMap
    {toFun:=fun z=>z.1 • equilateral (1,0) + z.2 • equilateral (0,1)
     map_add':=by intro x y;simp only [Prod.fst_add,Prod.snd_add,add_smul];abel
     map_smul':=by intro c z;simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,RingHom.id_apply,smul_add,smul_smul]}

theorem layout_mesh (R:ℝ) (i:Site):layout (axialMesh R i)=GPSPlane.scaled R i:=by
  change ((axialMesh R i).1 • equilateral (1,0) + (axialMesh R i).2 • equilateral (0,1))=GPSPlane.scaled R i
  ext k;fin_cases k <;> simp [axialMesh,latticeCoordinates,GPSPlane.scaled,equilateral,PiLp.smul_apply,smul_eq_mul] <;> ring

def chartPatch (η a:ℝ) (B:Set GPSPlane.Plane) (j:Site):Set (ℝ×ℝ):=
  if (patch η j∩layout ⁻¹' thickening a B).Nonempty then patch η j else ∅

theorem patch_safe {η a b R:ℝ} (rp:0<R) (margin:a+‖layout‖*(6*η)+(2/3:ℝ)/R≤b)
    (B:Set GPSPlane.Plane) (j:Site) {i:Site} (yes:axialMesh R i∈chartPatch η a B j):
    tile R i⊆thickening b B:=by
  unfold chartPatch at yes
  split_ifs at yes with E
  · obtain ⟨x,own,hit⟩:=E
    obtain ⟨z,mem,inner⟩:=mem_thickening_iff.mp hit
    have d:dist (axialMesh R i) x≤6*η:=(dist_triangle _ (center η j) _).trans (by
      have l:=Metric.mem_ball.mp yes;have r:=Metric.mem_ball.mp own;rw [dist_comm (center η j) x];linarith only [l,r])
    have dd:=((layout.dist_le_opNorm (axialMesh R i) x).trans (mul_le_mul_of_nonneg_left d (norm_nonneg _)))
    rw [layout_mesh] at dd
    intro w W;apply mem_thickening_iff.mpr ⟨z,mem,?_⟩
    have P:=dist_to_equilateralVoronoi_center_le rp W
    have H:=dist_triangle w (GPSPlane.scaled R i) z
    have K:=dist_triangle (GPSPlane.scaled R i) (layout x) z
    change dist (layout x) z<a at inner
    rw [div_eq_mul_inv] at margin
    linarith only [P,H,K,dd,inner,margin]
  · exact yes.elim

theorem selected_cover {η a R:ℝ} (rp:0<R) (ep:0<η) {h:ℕ} (size:(h+1:ℝ)<η*R)
    (B:Set GPSPlane.Plane) (i:Site) (near:GPSPlane.scaled R i∈thickening a B):
    boxAround i (h+1)⊆axialMesh R ⁻¹' chartPatch η a B (address η (axialMesh R i)):=by
  let j:=address η (axialMesh R i)
  have own:axialMesh R i∈patch η j:=Metric.mem_ball.mpr ((rounding ep _).trans_lt (by linarith))
  have hit:(patch η j∩layout ⁻¹' thickening a B).Nonempty:=⟨_,own,by change layout (axialMesh R i)∈thickening a B;rwa [layout_mesh]⟩
  change boxAround i (h+1)⊆axialMesh R ⁻¹' chartPatch η a B j
  rw [chartPatch,ite_eq_left hit];exact ball_cover rp ep size i

/-- Boundedness is geometric-only and can be fixed from the quad, before
choosing the mesh. Only finitely many of the fixed charts are then active. -/
theorem finite_selected {η a L:ℝ} (ep:0<η) (B:Set GPSPlane.Plane)
    (bound:∀x,layout x∈thickening a B→dist x 0≤L):
    {j:Site|(chartPatch η a B j).Nonempty}.Finite:=by
  apply (finite_addresses (B:=L+3*η) ep).subset
  intro j hj
  change (chartPatch η a B j).Nonempty at hj
  unfold chartPatch at hj
  split_ifs at hj with active
  · obtain ⟨x,own,near⟩:=active
    refine ⟨center η j,Metric.mem_closedBall.mpr ((dist_triangle _ x _).trans ?_),?_⟩
    · have h:=Metric.mem_ball.mp own;rw [dist_comm (center η j) x];linarith only [h,bound x near]
    · ext <;> simp [center,address,ep.ne']
  · simp only [Set.not_nonempty_empty] at hj

#print axioms layout_mesh
#print axioms patch_safe
#print axioms selected_cover
#print axioms finite_selected
end KiwiLean.R404.Triangular.GPSNetwork.Grid
