import KiwiLean.R404.RingReplicaArcSelect
import KiwiLean.R404.RingReplicaTrueCorner
import KiwiLean.R404.RingPhaseBudget
import KiwiLean.R404.RingReplicaSmoothWindow
import Mathlib.Topology.UniformSpace.HeineCantor
/-! # Physical marks and true conformal angles simultaneously on every large replica
For each fixed source shape the threshold is uniform over ALL desired angles
and all normalized lattice charts at the remote scale. "Corner" is the actual
exposed hexagon corner, not a prime-end whose physical position is guessed. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Filter Metric Complex Real Boundary KiwiLean.R404.Triangular
open scoped Topology
theorem true_marked_core_replicas {V:Set Site} (D:DiskMap V) (dom:Domain V) {t ε:ℝ}
    (tp:0<t) (small:t<1) (ep:0<ε):
    let E:=D.map '' closedBall (0:ℂ) t
    ∀ᶠ c:ℝ in atTop,let W:=physicalBlowup c E
      Domain W ∧ ∀ (J:DiskMap W) (a:ℝ),∃X:ℂ,Corner X ∧ X∈frontier (tileRegion W) ∧
        dist (J.project X) (direction a)<ε ∧ dist ((c:ℂ)⁻¹*X) (D.map ((t:ℂ)*direction a))<ε :=by
  let E:=D.map '' closedBall (0:ℂ) t
  have cont:=D.regular.2
  rw [closure_ball _ one_ne_zero] at cont
  obtain ⟨d,dp,uniform⟩:=Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:ℂ) 1).uniformContinuousOn_of_continuous cont) (ε/2) (half_pos ep)
  let δ:=min (d/4) (ε/4)
  have dp':0<δ:=lt_min (by positivity) (by positivity)
  let b:=min δ π
  have bp:0<b:=lt_min dp' pi_pos
  have bd:b≤δ:=min_le_left ..
  have bmax:b≤2*π:=(min_le_right ..).trans (by linarith only [pi_pos])
  obtain ⟨u,tu,u1,step,budget⟩:=phase_budget tp small dp' bp
  have up:=tp.trans tu
  have vanish:Tendsto (fun r:ℝ=>tileConstant*r^(-holder)) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop holder_pos).const_mul tileConstant
  obtain ⟨L,mesh⟩:=eventually_atTop.mp (vanish.eventually_lt_const (half_pos ep))
  have base:0<t*radius V:=mul_pos tp D.pos
  have tiny:∀ᶠ c:ℝ in atTop,2/c<ε/2:=by
    filter_upwards [eventually_gt_atTop (4/ε)] with c large
    have cp:0<c:=lt_trans (by positivity) large
    apply (div_lt_iff₀ cp).mpr
    have full:4<c*ε:=(div_lt_iff₀ ep).mp large
    linarith only [full]
  filter_upwards [smooth_replicas_window D dom tp tu u1.le,tiny,eventually_ge_atTop (L/(t*radius V)),
    eventually_ge_atTop (1:ℝ)] with c h hsmall meshLarge big
  let W:=physicalBlowup c E
  have cp:0<c:=by linarith only [big]
  have cnz:(c:ℂ)≠0:=by exact_mod_cast cp.ne'
  obtain ⟨realDom,_,upper,lower,_⟩:=h
  have pix:=mesh (radius W) (((div_le_iff₀ base).mp meshLarge).trans lower)
  refine ⟨realDom,?_⟩
  intro J a
  obtain ⟨θ,loc,fit⟩:=replica_good_arc D J cp up u1.le bp bmax dp' upper lower budget a
  let x:=(c:ℂ)⁻¹*J.map (direction θ)
  have raw:=J.map_closure (mem_closedBall_zero_iff.mpr (Boundary.unit θ).le)
  rw [closure_tiles] at raw
  obtain ⟨v,hv,eq⟩:=upper raw
  have xv:x=v:=by change (c:ℂ)⁻¹*J.map (direction θ)=v;rw [←eq,inv_mul_cancel_left₀ cnz]
  obtain ⟨k,hk,kv⟩:=hv
  have home:x∈tileRegion V:=by rw [xv,←kv];exact D.into (ball_subset_ball u1.le hk)
  have punit:D.project x∈closedBall (0:ℂ) 1:=ball_subset_closedBall (D.onto home)
  have key:=phase_move tp.le tu.le small.le loc
  have near:dist (D.project x) ((t:ℂ)*direction a)<d:=by
    have delta4:δ≤d/4:=min_le_left ..
    exact (dist_triangle ..).trans_lt ((add_lt_add_of_lt_of_le fit key).trans (by linarith only [step,bd,delta4,dp']))
  have endUnit:(t:ℂ)*direction a∈closedBall (0:ℂ) 1:=by
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tp,Boundary.unit,mul_one]
    exact small.le
  have physical:=uniform _ punit _ endUnit near
  rw [D.right (subset_closure home)] at physical
  obtain ⟨X,corner,front,arg,atX⟩:=replica_corner_after_localization J realDom cp (good:=⟨θ,loc,physical⟩)
  have angular:b≤ε/4:=bd.trans (min_le_right ..)
  exact ⟨X,corner,front,by linarith only [arg,pix,angular,ep],by linarith only [atX,hsmall]⟩
#print axioms true_marked_core_replicas
end KiwiLean.R398.Arm.Transform.Stop.Peel
