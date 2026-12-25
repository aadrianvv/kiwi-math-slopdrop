import KiwiLean.R404.RingReplicaSmoothEscape
import KiwiLean.R404.RingPhysicalBlowupLimit
import KiwiLean.R404.RingReplicaOpenCore
/-! # Arbitrarily fine actual replicas of the same original physical conformal-core shape
Every finite original board and radius θ<1 admit genuine lattice replicas at
every sufficiently fine real rescaling. They contain the original scaled
open θ-core exactly; their entire open region fits into the original scaled
u-core for each u>θ. Therefore THEIR real conformal radius, not an arbitrary
fitted radius, is between c θ r(V) and c u r(V). -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Filter Metric Complex KiwiLean.R404.Triangular
theorem smooth_replicas_window {V:Set Site} (D:DiskMap V) (dom:Domain V)
    {t u:ℝ} (tp:0<t) (ltu:t<u) (u1:u≤1) :
    let E:=D.map '' closedBall (0:ℂ) t
    ∀ᶠ c:ℝ in atTop,let W:=physicalBlowup c E
      Domain W ∧ dilate c (conformalCore D t)⊆tileRegion W ∧
        unionTiles W⊆dilate c (conformalCore D u) ∧ c*(t*radius V)≤radius W ∧ radius W≤c*(u*radius V):=by
  let E:=D.map '' closedBall (0:ℂ) t
  have unit:closedBall (0:ℂ) t⊆ball (0:ℂ) 1:=closedBall_subset_ball (ltu.trans_le u1)
  have cont:=D.regular.2
  rw [closure_ball _ one_ne_zero] at cont
  have compactE:IsCompact E:=(isCompact_closedBall (0:ℂ) t).image_of_continuousOn
    (cont.mono (unit.trans ball_subset_closedBall))
  have connected:IsPreconnected E:=(convex_closedBall (0:ℂ) t).isPreconnected.image _
    (cont.mono (unit.trans ball_subset_closedBall))
  have zero:(0:ℂ)∈E:=⟨0,mem_closedBall_self tp.le,D.zero⟩
  have escape:PositiveExteriorEscape E:=fun _ h _=>physical_escape_of_convex_chart dom D
    (convex_closedBall (0:ℂ) t) (isCompact_closedBall (0:ℂ) t) unit h _
  obtain ⟨B,bd⟩:=compactE.isBounded.subset_closedBall (0:ℂ)
  have fits:E⊆conformalCore D u:=image_mono (closedBall_subset_ball ltu)
  have source:=physical_replicas_converge connected zero (fun z hz=>mem_closedBall_zero_iff.mp (bd hz))
    escape (conformal_core_open D u1) fits
  have full:= (isCompact_closedBall (0:ℂ) 1).image_of_continuousOn cont
  obtain ⟨B',all⟩:=full.isBounded.subset_closedBall (0:ℂ)
  have ub:conformalCore D u⊆closedBall (0:ℂ) B':=(image_mono
    ((ball_subset_ball u1).trans ball_subset_closedBall)).trans all
  filter_upwards [source,eventually_ge_atTop (1:ℝ)] with c h large
  let W:=physicalBlowup c E
  have cp:0<c:=by linarith only [large]
  have low:dilate c (conformalCore D t)⊆tileRegion W:=by
    apply interior_maximal _ (dilate_open cp (conformal_core_open D (ltu.le.trans u1)))
    rintro _ ⟨z,hz,rfl⟩
    exact h.2.1 (image_mono ball_subset_closedBall hz)
  have high:unionTiles W⊆dilate c (conformalCore D u):=dilate_from_preimage cp h.2.2
  exact ⟨h.1,low,high,replica_radius_sandwich D cp tp ltu.le u1 low (interior_subset.trans high) ub⟩
#print axioms smooth_replicas_window
end KiwiLean.R398.Arm.Transform.Stop.Peel
