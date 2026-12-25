import KiwiLean.R404.RingReplicaOpenCore
import KiwiLean.R398.PeelTileClosure
import KiwiLean.R398.PeelTileLoss
/-! # The true complex transition map between a physical lattice replica and its source
Its derivative is the quotient of their actual conformal radii; no conformal
normalization is freely adjusted afterwards and no arbitrary boundary map is asserted. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel
open Set Filter Metric Complex KiwiLean.R404.Triangular
open scoped Topology
def replicaTransition {V W:Set Site} (D:DiskMap V) (J:DiskMap W) (c:ℝ) (z:ℂ) :=
  D.project ((c:ℂ)⁻¹*J.map z)
theorem replica_transition_true {V W:Set Site} (D:DiskMap V) (J:DiskMap W) {c u:ℝ}
    (cp:0<c) (u1:u≤1) (upper:unionTiles W⊆dilate c (conformalCore D u)):
    let g:=replicaTransition D J c
    DiffContOnCl ℂ g (ball 0 1) ∧ g 0=0 ∧
    (∀z∈closedBall (0:ℂ) 1,g z∈ball (0:ℂ) u) ∧ deriv g 0=(((radius W)/(c*radius V):ℝ):ℂ) := by
  let f:=fun z:ℂ=>(c:ℂ)⁻¹*J.map z
  have nz:(c:ℂ)≠0:=by exact_mod_cast cp.ne'
  have map0:f 0=0:=by simp only [f,J.zero,mul_zero]
  have rangeF : MapsTo f (closedBall 0 1) (conformalCore D u):=by
    intro z hz
    have raw:=J.map_closure hz
    rw [closure_tiles] at raw
    obtain ⟨x,hx,eq⟩:=upper raw
    change (c:ℂ)⁻¹*J.map z∈_
    rwa [←eq,inv_mul_cancel_left₀ nz]
  have applies:conformalCore D u⊆tileRegion V:=by
    rintro z ⟨v,hv,rfl⟩;exact D.into (ball_subset_ball u1 hv)
  have fMaps:=fun z (hz:z∈closedBall (0:ℂ) 1)=>applies (rangeF hz)
  have cont:ContinuousOn f (closure (ball (0:ℂ) 1)):=
    continuousOn_const.mul J.regular.2
  have openF : DifferentiableOn ℂ f (ball 0 1) :=
    (differentiableOn_const _).mul J.regular.1
  have regular:DiffContOnCl ℂ (replicaTransition D J c) (ball 0 1):=by
    refine ⟨D.back.1.comp openF (fun z hz=>fMaps z (ball_subset_closedBall hz)),?_⟩
    exact D.back.1.continuousOn.comp cont fun z hz=>fMaps z (by simpa only [closure_ball (0:ℂ) one_ne_zero] using hz)
  have closed:∀z∈closedBall (0:ℂ) 1,replicaTransition D J c z∈ball (0:ℂ) u:=by
    intro z hz
    obtain ⟨v,hv,eq⟩:=rangeF hz
    change D.project (f z)∈ball 0 u
    rwa [←eq,D.left (ball_subset_closedBall ((ball_subset_ball u1) hv))]
  have input:=J.differentiable.hasDerivAt
  rw [J.deriv_map] at input
  have df:HasDerivAt f ((c:ℂ)⁻¹*(radius W:ℂ)) 0:=input.const_mul _
  have orig:DifferentiableAt ℂ D.project 0:=D.back.1.differentiableAt (isOpen_interior.mem_nhds D.origin)
  have dp:HasDerivAt D.project (radius V:ℂ)⁻¹ (f 0):=by
    rw [map0,←D.deriv_project];exact orig.hasDerivAt
  have dd:deriv (replicaTransition D J c) 0=(radius V:ℂ)⁻¹*((c:ℂ)⁻¹*(radius W:ℂ)):=(dp.comp 0 df).deriv
  refine ⟨regular,by change D.project (f 0)=0;rw [map0,D.back_zero],closed,dd.trans ?_⟩
  push_cast
  ring
#print axioms replica_transition_true
end KiwiLean.R398.Arm.Transform.Stop.Peel
