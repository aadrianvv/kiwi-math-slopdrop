import KiwiLean.R404.RingRimLines
import Mathlib.Topology.MetricSpace.ProperSpace.Real
noncomputable section
namespace KiwiLean.R404.RingTransfer
open Set Metric Complex Filter
open scoped Topology
theorem close_to_sentinel (i:Bool) (t:ℝ) {h:ℝ} (hp:0<h) :
    ∃ d:ℝ,0<d ∧ ∀ z:ℂ,‖z‖≤1 → 1-d≤‖z‖ → |axis i z-t|≤d →
      ∃u∈sentinels i t,dist z u<h := by
  let F:=⋂u∈sentinels i t,{z:ℂ | h≤dist z u}
  let K:=closedBall (0:ℂ) 1 ∩ F
  have closed:IsClosed F:=isClosed_biInter fun u _=>isClosed_le continuous_const (continuous_id.dist continuous_const)
  have comp:IsCompact K:=(isCompact_closedBall _ _).inter_right closed
  let f:=fun z:ℂ => (1-‖z‖)+|axis i z-t|
  have cont:Continuous f:=(continuous_const.sub continuous_norm).add (((axis_cont i).sub continuous_const).abs)
  have good (z:ℂ) (mem:z∈K):0<f z:=by
    obtain ⟨ball,bad⟩:=mem
    have unit:=mem_closedBall_zero_iff.mp ball
    by_contra! no
    have ai:=abs_nonneg (axis i z-t)
    change 1-‖z‖+|axis i z-t|≤0 at no
    have u:‖z‖=1:=by linarith only [no,ai,unit]
    have ax:axis i z=t:=sub_eq_zero.mp (abs_eq_zero.mp (by linarith only [no,ai,unit]))
    have far:=mem_iInter₂.mp bad z (show z∈sentinels i t from ⟨u,ax⟩)
    change h≤dist z z at far
    exact (not_le_of_gt hp) (by simpa only [dist_self] using far)
  rcases K.eq_empty_or_nonempty with emp|ne
  · refine ⟨1,by norm_num,?_⟩
    intro z zn _ _
    by_contra! miss
    have zz:z∈K:=⟨mem_closedBall_zero_iff.mpr zn,mem_iInter₂.mpr miss⟩
    rw [emp] at zz;exact zz
  obtain ⟨a,ma,mn⟩:=comp.exists_isMinOn ne cont.continuousOn
  have fa:=good a ma
  refine ⟨f a/3,by linarith,?_⟩
  intro z zn zfar za
  by_contra! miss
  have mz:z∈K:=⟨mem_closedBall_zero_iff.mpr zn,mem_iInter₂.mpr miss⟩
  have n:=mn mz
  change f a≤1-‖z‖+|axis i z-t| at n
  linarith only [fa,n,zfar,za]

/-- First choose a finite line grid and all of its intersections with the
unit circle. Only then need tiny neighborhoods and the mesh be chosen. -/
theorem rim_sentinel_grid {b:ℝ} (bp:0<b) : ∃ T:Finset ℝ,∃ U:Finset ℂ,
    (∀u∈U,‖u‖=1) ∧
    (∀ x y:ℂ,‖x‖≤1 → ‖y‖≤1 → b≤dist x y → ∃i:Bool,∃t∈T,
      (axis i x≤t ∧ t≤axis i y) ∨ (axis i y≤t ∧ t≤axis i x)) ∧
    (∀h:ℝ,0<h → ∃d:ℝ,0<d ∧ ∀i:Bool,∀t∈T,∀z:ℂ,‖z‖≤1 → 1-d≤‖z‖ →
      |axis i z-t|≤d → ∃u∈U,dist z u<h) := by
  classical
  obtain ⟨T,split⟩:=macroscopic_midlines bp
  let I:=Bool×{t:ℝ//t∈T}
  let U:=Finset.univ.biUnion (fun j:I=>(sentinels_finite j.1 j.2).toFinset)
  have mem (j:I) {u:ℂ} (hit:u∈sentinels j.1 j.2):u∈U:=
    Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,(sentinels_finite ..).mem_toFinset.mpr hit⟩
  refine ⟨T,U,?_,split,?_⟩
  · intro u hu
    obtain ⟨j,_,hj⟩:=Finset.mem_biUnion.mp hu
    exact ((sentinels_finite ..).mem_toFinset.mp hj).1
  intro h hp
  have ev (j:I):∀ᶠ d in 𝓝[>] (0:ℝ),∀z:ℂ,‖z‖≤1 → 1-d≤‖z‖ →
      |axis j.1 z-j.2.val|≤d → ∃u∈U,dist z u<h := by
    obtain ⟨a,ap,works⟩:=close_to_sentinel j.1 j.2 hp
    filter_upwards [(eventually_lt_nhds ap).filter_mono nhdsWithin_le_nhds] with d da
    intro z zn zf za
    obtain ⟨u,hu,near⟩:=works z zn (by linarith) (za.trans da.le)
    exact ⟨u,mem j hu,near⟩
  obtain ⟨d,pos,all⟩:=((show ∀ᶠ d in 𝓝[>] (0:ℝ),0<d from self_mem_nhdsWithin).and
    (Filter.eventually_all.mpr ev)).exists
  exact ⟨d,pos,fun i t ht=>all (i,⟨t,ht⟩)⟩
#print axioms close_to_sentinel
#print axioms rim_sentinel_grid
end KiwiLean.R404.RingTransfer
