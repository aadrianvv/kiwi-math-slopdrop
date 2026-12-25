import KiwiLean.R404.RingOriginalAngleLifts
import KiwiLean.R398.PeelMarks
import KiwiLean.R398.PeelBoundaryArc
/-! # One actual replica pointed board with *all four* correctly ordered marks
Individual lifted angles are re-based at the same actual exposed corner. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Filter Metric Complex Real Cardy Boundary KiwiLean.R404.Triangular
open scoped Topology
theorem true_original_four_marks {V W:Set Site} (D:Pointed V) (J:DiskMap W) (b:Triple) {c e:ℝ}
    (gp:∀k,4*e<b k ∧ b k<2*π-4*e) (g01:8*e<b 1-b 0) (g12:8*e<b 2-b 1)
    (good:∀u:ℝ,∃X:ℂ,Corner X ∧ X∈frontier (tileRegion W) ∧
        dist (J.project X) (direction u)<e ∧ dist ((c:ℂ)⁻¹*X) (D.map (direction u))<e):
    ∃ (P:Pointed W) (a:Triple),Corner (P.edge 0) ∧ Tagged P a ∧ ‖a-b‖≤4*e ∧
      dist ((c:ℂ)⁻¹*P.edge 0) (D.edge 0)<e ∧ ∀k,dist ((c:ℂ)⁻¹*P.edge (a k)) (D.edge (b k))<e :=by
  let d:=D.d.arg
  have ed:direction d=D.d:=Boundary.argument D.unit
  have span (s:ℝ):D.map (direction (d+s))=D.edge s:=by
    have mul: direction (d+s)=direction d*direction s:=ray_add d s
    rw [mul,ed];rfl
  obtain ⟨u0,h0,c0,p0⟩:=good_original_angle D.toDiskMap J good d
  choose v hv cv pv using fun k=>good_original_angle D.toDiskMap J good (d+b k)
  let a:Triple:=fun k=>v k-u0
  let O:Pointed W:=⟨J,1,norm_one⟩
  let P:=O.repoint u0
  have base:P.edge 0=J.map (direction u0):=by
    rw [show P.edge 0=O.edge (u0+0) from O.repoint_edge ..,add_zero];simp only [O,Pointed.edge,one_mul]
  have kth (k:Fin 3):P.edge (a k)=J.map (direction (v k)):=by
    rw [show P.edge (a k)=O.edge (u0+(v k-u0)) from O.repoint_edge ..,
      show u0+(v k-u0)=v k by ring];simp only [O,Pointed.edge,one_mul]
  have close (k:Fin 3):|a k-b k|<4*e:=by
    change |v k-u0-b k|<_
    rw [abs_lt]; obtain ⟨l,h⟩:=abs_lt.mp (hv k);obtain ⟨ll,hh⟩:=abs_lt.mp h0
    constructor <;> linarith only [l,h,ll,hh]
  have nonneg:0≤4*e:=(abs_nonneg _).trans (close 0).le
  refine ⟨P,a,base.symm ▸ c0,⟨?_,fun k=>(kth k).symm ▸ cv k,?_,?_⟩,?_,?_,?_⟩
  · intro k;obtain ⟨l,h⟩:=abs_lt.mp (close k);exact ⟨by linarith only [(gp k).1,l],by linarith only [(gp k).2,h]⟩
  · linarith only [g01,(abs_lt.mp (close 0)).2,(abs_lt.mp (close 1)).1]
  · linarith only [g12,(abs_lt.mp (close 1)).2,(abs_lt.mp (close 2)).1]
  · exact (pi_norm_le_iff_of_nonneg nonneg).mpr (fun k=>by simpa only [Pi.sub_apply,Real.norm_eq_abs] using (close k).le)
  · rwa [base,D.edge_zero,←ed]
  intro k
  rw [kth,←span];exact pv k
#print axioms true_original_four_marks
end KiwiLean.R398.Arm.Transform.Stop.Peel
