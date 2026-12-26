import KiwiLean.S0003.ClosedQuadraticDomain
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
/-! Observe a physical L² field on a subregion. Both the hard zero-observation
domain and every finite quadratic potential are explicit subgraphs, on the
same ambient space as the original compact Dirichlet form. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set
open scoped RealInnerProductSpace
variable {H J : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup J] [InnerProductSpace ℝ J] {G : Set (H×ℝ)}

def hardObservationGraph (G:Set (H×ℝ)) (L:H→L[ℝ] J) : Set (H×ℝ) :=
  {z|z∈G ∧ L z.1=0}

def softObservationGraph (G:Set (H×ℝ)) (L:H→L[ℝ] J) (a:ℝ) : Set (H×ℝ) :=
  {z| (z.1,z.2-a*‖L z.1‖^2)∈G}

theorem hardObservationGraph_closed (cl:IsClosed G) (L:H→L[ℝ] J) :
    IsClosed (hardObservationGraph G L) :=
  cl.inter (isClosed_eq (L.continuous.comp continuous_fst) continuous_const)

theorem softObservationGraph_closed (cl:IsClosed G) (L:H→L[ℝ] J) (a:ℝ) :
    IsClosed (softObservationGraph G L a) :=
  cl.preimage (continuous_fst.prodMk (continuous_snd.sub
    (continuous_const.mul ((L.continuous.comp continuous_fst).norm.pow 2))))

theorem hardObservationCore (h:QuadraticCore G) (L:H→L[ℝ] J) :
    QuadraticCore (hardObservationGraph G L) where
  zero:=⟨h.zero,L.map_zero⟩
  pos:=fun z hz=>h.pos z hz.1
  smul:=by
    rintro c z ⟨zg,pz⟩
    exact ⟨h.smul c zg, by change L (c • z.1)=0;rw [L.map_smul,pz,smul_zero]⟩
  par:=by
    rintro z ⟨zg,pz⟩ w ⟨wg,pw⟩
    obtain ⟨s,t,ps,pt,le⟩:=h.par z zg w wg
    exact ⟨s,t,⟨ps,by simp only [map_add,pz,pw,add_zero]⟩,
      ⟨pt,by simp only [map_sub,pz,pw,sub_zero]⟩,le⟩

theorem softObservationCore (h:QuadraticCore G) (L:H→L[ℝ] J) (a:ℝ) (an:0≤a) :
    QuadraticCore (softObservationGraph G L a) where
  zero:=by simpa only [softObservationGraph,mem_ofPred_eq,map_zero,norm_zero,zero_pow (by decide : 2≠0),
    mul_zero,sub_zero] using h.zero
  pos:=by
    rintro ⟨u,s⟩ hz
    have le:=h.pos (u,s-a*‖L u‖^2) hz
    change 0≤s-a*‖L u‖^2 at le
    linarith [mul_nonneg an (sq_nonneg ‖L u‖)]
  smul:=by
    rintro c ⟨u,s⟩ hz
    change (c • u,c^2*s-a*‖L (c • u)‖^2)∈G
    have e:c^2*s-a*‖L (c • u)‖^2=c^2*(s-a*‖L u‖^2):=by
      rw [L.map_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs];ring
    rw [e]
    exact h.smul c hz
  par:=by
    rintro ⟨u,s⟩ hu ⟨v,t⟩ hv
    obtain ⟨p,q,hp,hq,le⟩:=h.par (u,s-a*‖L u‖^2) hu (v,t-a*‖L v‖^2) hv
    refine ⟨p+a*‖L (u+v)‖^2,q+a*‖L (u-v)‖^2,?_,?_,?_⟩
    · change (u+v,p+a*‖L (u+v)‖^2-a*‖L (u+v)‖^2)∈G
      rwa [add_sub_cancel_right]
    · change (u-v,q+a*‖L (u-v)‖^2-a*‖L (u-v)‖^2)∈G
      rwa [add_sub_cancel_right]
    · change p+q≤2*((s-a*‖L u‖^2)+(t-a*‖L v‖^2)) at le
      change p+a*‖L (u+v)‖^2+(q+a*‖L (u-v)‖^2)≤2*(s+t)
      rw [map_add,map_sub]
      have act:=parallelogram_law_with_norm ℝ (L u) (L v)
      nlinarith only [le,congrArg (fun z:ℝ=>a*z) act]

#print axioms hardObservationCore
#print axioms softObservationCore
end KiwiLean.S0003

