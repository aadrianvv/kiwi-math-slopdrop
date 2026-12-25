import KiwiLean.R404.RingReplicaMarkedCore
/-! # On remote meshes, true corners realize the actual original physical AND angular marks
A single smooth subdomain and a single cofinal threshold work for all requested
angular positions. No accessibility, local connectivity, or uniform smoothness
is assumed across the input family. The diagonal is after choosing one board. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Filter Metric Complex Real Boundary KiwiLean.R404.Triangular
open scoped Topology
theorem original_marks_on_replicas {V:Set Site} (D:DiskMap V) (dom:Domain V)
    {ε:ℝ} (ep:0<ε) : ∀ᶠ t:ℝ in 𝓝[<] 1, 0<t ∧ t<1 ∧
    ∀ᶠ c:ℝ in atTop,let W:=physicalBlowup c (D.map '' closedBall (0:ℂ) t)
      Domain W ∧ ∀ (J:DiskMap W) (a:ℝ),∃X:ℂ,Corner X ∧ X∈frontier (tileRegion W) ∧
        dist (J.project X) (direction a)<ε ∧ dist ((c:ℂ)⁻¹*X) (D.map (direction a))<ε :=by
  have hc:=D.regular.2
  rw [closure_ball _ one_ne_zero] at hc
  obtain ⟨d,dp,bd⟩:=Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:ℂ) 1).uniformContinuousOn_of_continuous hc) (ε/2) (half_pos ep)
  have cut:∀ᶠ t:ℝ in 𝓝[<] 1,max 0 (1-d)<t:=
    (eventually_gt_nhds (max_lt (by norm_num : (0:ℝ)<1) (by linarith only [dp] : 1-d<1))).filter_mono nhdsWithin_le_nhds
  filter_upwards [cut,self_mem_nhdsWithin] with t large before
  have tp:0<t:=(le_max_left ..).trans_lt large
  have ht:t<1:=before
  have hd:1-t<d:=by linarith only [(le_max_right 0 (1-d)).trans_lt large]
  refine ⟨tp,ht,?_⟩
  filter_upwards [true_marked_core_replicas D dom tp ht (half_pos ep)] with c h
  refine ⟨h.1,?_⟩
  intro J a
  obtain ⟨X,trueX,on,ang,loc⟩:=h.2 J a
  have tz:(t:ℂ)*direction a∈closedBall (0:ℂ) 1:=by
    rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos tp,Boundary.unit,mul_one]
    exact ht.le
  have small:dist ((t:ℂ)*direction a) (direction a)<d:=by
    calc dist ((t:ℂ)*direction a) (direction a)=dist ((1:ℂ)*direction a) ((t:ℂ)*direction a):=by simp [dist_comm]
         _ =1-t:=by
           rw [dist_eq_norm,←sub_mul,norm_mul,Boundary.unit,mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,
             Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.le)]
         _ < d:=hd
  have near:=bd _ tz _ (mem_closedBall_zero_iff.mpr (Boundary.unit a).le) small
  exact ⟨X,trueX,on,ang.trans (half_lt_self ep),(dist_triangle ..).trans_lt ((add_lt_add loc near).trans_eq (add_halves ε))⟩
#print axioms original_marks_on_replicas
end KiwiLean.R398.Arm.Transform.Stop.Peel
