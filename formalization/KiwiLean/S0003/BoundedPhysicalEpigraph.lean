import KiwiLean.S0003.ClosedEpigraphMinimizer
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-! Compactness and attainment on a bounded normalization. Constants show that
an unrestricted Dirichlet-energy sublevel need not be compact, even on a
compact manifold. This lemma never assumes otherwise. The closed subgraph
may be the closure of tests vanishing on a neighborhood of a real obstacle. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set
variable {H:Type*} [NormedAddCommGroup H]

theorem normalized_subgraph_minimizer (G B:Set (H×ℝ)) (gb:B⊆G) (cl:IsClosed B)
    (nn:∀(u:H)(t:ℝ),(u,t)∈G→0≤t)
    (comp:∀a:ℝ,0≤a→IsCompact (closure {u:H|‖u‖≤a ∧ ∃s≤a,(u,s)∈G}))
    (feas:∃u:H,‖u‖=1 ∧ ∃t,(u,t)∈B):
    ∃u:H,‖u‖=1 ∧ (u,closedEnergy B u)∈B ∧
      ∀v:H,‖v‖=1→(energyFiber B v).Nonempty→closedEnergy B u≤closedEnergy B v:=by
  let S:Set H:={u|‖u‖=1}
  have SC:IsClosed S:=isClosed_eq continuous_norm continuous_const
  let P:Set (H×ℝ):=B ∩ (S ×ˢ univ)
  have PC:IsClosed P:=cl.inter (SC.prod isClosed_univ)
  have PN(u:H)(s:ℝ)(h:(u,s)∈P):0≤s:=nn u s (gb h.1)
  have bounded (a:ℝ):IsCompact (energySublevel P a):=by
    let A:=max 1 a
    have an:0≤A:=zero_le_one.trans (le_max_left _ _)
    let T:=closure {u:H|‖u‖≤A ∧ ∃s≤A,(u,s)∈G}
    let K:=(T ×ˢ Icc 0 a) ∩ P
    have ck:IsCompact K:=((comp A an).prod isCompact_Icc).inter_right PC
    have eq:Prod.fst '' K=energySublevel P a:=by
      ext u
      constructor
      · rintro ⟨⟨v,s⟩,h,rfl⟩
        exact ⟨s,h.1.2.2,h.2⟩
      · rintro ⟨s,sa,ps⟩
        have norm:‖u‖=1:=ps.2.1
        have lim:a≤A:=le_max_right _ _
        have inT:u∈T:=subset_closure ⟨norm.le.trans (le_max_left _ _),s,sa.trans lim,gb ps.1⟩
        exact ⟨(u,s),⟨⟨inT,PN u s ps,sa⟩,ps⟩,rfl⟩
    rw [←eq];exact ck.image continuous_fst
  obtain ⟨v,nv,t,ht⟩:=feas
  obtain ⟨u,nu,t,ut,low⟩:=closed_epigraph_minimum P S PC SC PN bounded
    ⟨v,nv,t,ht,nv,mem_univ t⟩
  have bn (u:H)(s:ℝ)(h:(u,s)∈B):0≤s:=nn u s (gb h)
  have ub: (u,closedEnergy B u)∈B:=closedEnergy_mem B cl bn u ⟨t,ut.1⟩
  have le:closedEnergy B u≤t:=csInf_le ⟨0,fun _ hs=>bn u _ hs⟩ ut.1
  refine ⟨u,nu,ub,?_⟩
  intro w nw hw
  have wb: (w,closedEnergy B w)∈B:=closedEnergy_mem B cl bn w hw
  exact le.trans (low w nw _ ⟨wb,nw,mem_univ _⟩)

#print axioms normalized_subgraph_minimizer
end KiwiLean.S0003
