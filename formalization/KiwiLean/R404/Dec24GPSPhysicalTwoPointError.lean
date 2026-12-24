import KiwiLean.R404.Dec24GPSRemoteCircleError
import KiwiLean.R404.Dec23EuclideanMaxRadius
import KiwiLean.R404.TriangularArmIndependence

/-! The missed far-circle term in the GPS second moment, in the *original
critical iid configuration*. Two true physical annulus particles need not
belong to one cluster. Their separate short-arm prices survive the error
from deleting the intermediate buffer, in addition to the RSW shield cost. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Real Metric MeasureTheory ProbabilityTheory KiwiLean.R398.Arm Pivotal KiwiLean.R404.GPSOccupation
open KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile
open scoped ENNReal Classical

private theorem raw_gate_forces_axial {o : ℂ} {B : ℝ} (large : 4≤B) {x : Site}
    (inner : dist (center x) o ≤ B/4) {L : ℕ} (size : 4*(L:ℝ)≤B) :
    {w | occupiedCircleGate o B w x} ⊆ fullPlaneArm x L := by
  rintro w ⟨s,path,v,vt,hit⟩
  have cx : dist (center s) (center x)=euclideanRadius (s-x) := by
    rw [center_dist,dist_eq_norm,euclideanRadius]
    have eq : equilateral (s-x)+equilateral x=equilateral s := by
      rw [←equilateral_add,sub_add_cancel]
    rw [eq_sub_iff_add_eq.mpr eq]
  have t := dist_triangle v (center s) o
  have u := dist_triangle (center s) (center x) o
  rw [cx] at u
  have H := euclideanRadius_le_two_siteRadius (s-x)
  have f : (L:ℝ) ≤ (siteRadius (s-x):ℝ) := by
    linarith only [t,u,H,vt |> tile_bound,hit,inner,size,large]
  exact ⟨s,(show L≤siteRadius (s-x) by exact_mod_cast f),path⟩

private theorem short_axial_local (z : Site) (L : ℕ) :
    SiteLocal (boxAround z L) (fullPlaneArm z L) := by
  intro u v eq
  rw [fullPlaneArm_eq_preimage_box]
  change ((fun s : boxAround z L => u s.val) ∈ localBoxArm z L) ↔ _
  have f : (fun s : boxAround z L => u s.val) = (fun s => v s.val) := funext (fun s => eq _ s.property)
  rw [f]
  rfl

theorem physical_two_arm_remote_replacement {c : ℝ} (rs : AnnularSearchRSW c)
    {U : Set Site} {a m L : ℕ} (a0 : 20≤a) {o : ℂ} {B : ℝ} (large : 4≤B)
    (size : 4*(L:ℝ)≤B) {x y : Site} (cx : dist (center x) o≤B/4) (cy : dist (center y) o≤B/4)
    (all : circleReadBoard o B⊆U) (room : ∀z∈boxAround 0 (a*4^m),dist (center z) o+1<B)
    (base : latticeDist 0 x+L≤a) (away : a*4^m+L < latticeDist 0 y)
    (apart : 2*L<latticeDist x y) :
    (siteLaw critical).real ({w | occupiedCircleGate o B w x} ∩ ({w | occupiedCircleGate o B w y} \
      (project (exteriorCoordinates U a) ⁻¹' exteriorCircleTest U a o B y))) ≤
       ((siteLaw critical).real (fullPlaneArm x L) * (siteLaw critical).real (fullPlaneArm y L))*(1-c)^m := by
  let A:=boxAround x L ∪ boxAround y L
  let E:=fullPlaneArm x L ∩ fullPlaneArm y L
  have sub : Disjoint A (shieldingSites a m) := by
    apply disjoint_left.mpr
    intro z zA zs
    rcases zA with h|h
    · have hL : latticeDist x z≤L := h
      exact zs.2 ((latticeDist_triangle 0 x z).trans (by omega))
    · have hL : latticeDist z y≤L := (latticeDist_comm y z) ▸ (show latticeDist y z≤L from h)
      have high : latticeDist 0 z≤a*4^m := zs.1
      have hh := latticeDist_triangle 0 z y
      omega
  have far : y∉boxAround 0 (a*4^m) := fun h => by
    have H : latticeDist 0 y≤a*4^m := h
    omega
  have n := remote_circle_error_price (U:=U) (E:=E) (A:=A) rs a0 (cy.trans (by linarith)) all room far
    ((finite_boxAround x L).union (finite_boxAround y L)) ((short_axial_local x L).inter (short_axial_local y L)) sub
  rw [show (siteLaw critical).real E = _ from fullPlaneArm_inter_eq_product critical apart] at n
  apply le_trans (measureReal_mono (μ:=siteLaw critical) _ (measure_ne_top _ _)) n
  rintro w ⟨xx,yy,no⟩
  exact ⟨⟨raw_gate_forces_axial large cx size xx,raw_gate_forces_axial large cy size yy⟩,yy,no⟩

#print axioms physical_two_arm_remote_replacement
end KiwiLean.R404.Triangular.RecordCross
end
