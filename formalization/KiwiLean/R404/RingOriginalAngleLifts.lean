import KiwiLean.R404.RingOriginalScaleMarks
import KiwiLean.R398.PeelBoundaryCircle
/-! # Exact real angular lifts of the actual original/replica marks -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Filter Metric Complex Real Boundary KiwiLean.R404.Triangular
open scoped Topology
theorem true_mark_angle_lift {W:Set Site} (J:DiskMap W) {X:ℂ} (x:X∈frontier (tileRegion W)) (a:ℝ):
    ∃u:ℝ,|u-a|≤2*dist (J.project X) (direction a) ∧ J.map (direction u)=X:=by
  let P:Pointed W:=⟨J,1,norm_one⟩
  have un:‖J.project X‖=1:=by simpa only [P,Pointed.relative,inv_one,one_mul] using P.relative_norm x
  let θ:=(J.project X).arg
  have eq:direction θ=J.project X:=Boundary.argument un
  obtain ⟨k,cost⟩:=Boundary.lift θ a
  refine ⟨θ-(k:ℝ)*(2*π),by rwa [eq] at cost,?_⟩
  have id:direction (θ-(k:ℝ)*(2*π))=direction θ:=by rw [←zsmul_eq_mul,Boundary.periodic.sub_zsmul_eq]
  rw [id,eq,J.right (frontier_subset_closure x)]
theorem good_original_angle {V W:Set Site} (D:DiskMap V) (J:DiskMap W) {c e:ℝ}
    (good:∀a:ℝ,∃X:ℂ,Corner X ∧ X∈frontier (tileRegion W) ∧
        dist (J.project X) (direction a)<e ∧ dist ((c:ℂ)⁻¹*X) (D.map (direction a))<e) (a:ℝ):
    ∃u:ℝ,|u-a|<2*e ∧ Corner (J.map (direction u)) ∧
      dist ((c:ℂ)⁻¹*J.map (direction u)) (D.map (direction a))<e:=by
  obtain ⟨X,z,fx,arg,loc⟩:=good a
  obtain ⟨u,close,eq⟩:=true_mark_angle_lift J fx a
  refine ⟨u,close.trans_lt (by linarith only [arg]),?_,?_⟩
  · rwa [eq]
  rwa [eq]
#print axioms true_mark_angle_lift
#print axioms good_original_angle
end KiwiLean.R398.Arm.Transform.Stop.Peel
