import KiwiLean.R404.RingReplicaPhaseMap
import KiwiLean.R404.RingPhaseMean
import KiwiLean.R404.RingPhaseSelect
/-! # A good physical boundary mark in every chosen angular window of the real replica
Only each individually selected mark, not every point of the boundary, is
matched. All windows use the same normalized source and target charts. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Filter Metric Complex Real KiwiLean.R404.Triangular KiwiLean.R404.RingTransfer
theorem replica_good_arc {V W:Set Site} (D:DiskMap V) (J:DiskMap W) {c t u b ε:ℝ}
    (cp:0<c) (up:0<u) (u1:u≤1) (bp:0<b) (bmax:b≤2*π) (ep:0<ε)
    (upper:unionTiles W⊆dilate c (conformalCore D u)) (lower:c*(t*radius V)≤radius W)
    (budget:2*π*(2*u*(u-t))<b*ε^2) (a:ℝ) :
    ∃θ∈Icc a (a+b),dist (D.project ((c:ℂ)⁻¹*J.map (circleMap 0 1 θ)))
        ((u:ℂ)*circleMap 0 1 θ)<ε := by
  let g:=replicaTransition D J c
  obtain ⟨reg,zero,disk,dv⟩:=replica_transition_true D J cp u1 upper
  have budget':t≤(deriv g 0).re:=by
    change t≤(deriv (replicaTransition D J c) 0).re
    rw [dv,Complex.ofReal_re]
    apply (le_div_iff₀ (mul_pos cp D.pos)).mpr
    linarith only [lower]
  have energy:=near_extremal_boundary_energy reg zero up.le (fun z h=>
    (mem_ball_zero_iff.mp (disk z (mem_closedBall_zero_iff.mpr h.le))).le) budget'
  let F:=fun z:ℂ=>‖g z-(u:ℂ)*z‖^2
  have cont:=reg.2
  rw [closure_ball (0:ℂ) one_ne_zero] at cont
  have cf:ContinuousOn F (sphere 0 1):=
    ((cont.mono sphere_subset_closedBall).sub (continuous_const.mul continuous_id).continuousOn).norm.pow _
  have cheap:2*π*circleAverage F 0 1<b*ε^2:=
    (mul_le_mul_of_nonneg_left energy (by positivity)).trans_lt budget
  obtain ⟨θ,loc,fit⟩:=choose_good_phase cf (fun _ _=>sq_nonneg _) bp bmax cheap a
  refine ⟨θ,loc,?_⟩
  rw [dist_eq_norm]
  change ‖g _- _‖<ε
  change ‖g (circleMap 0 1 θ)-(u:ℂ)*circleMap 0 1 θ‖^2<ε^2 at fit
  nlinarith only [fit,ep,sq_nonneg (‖g (circleMap 0 1 θ)-(u:ℂ)*circleMap 0 1 θ‖-ε)]
#print axioms replica_good_arc
end KiwiLean.R398.Arm.Transform.Stop.Peel
