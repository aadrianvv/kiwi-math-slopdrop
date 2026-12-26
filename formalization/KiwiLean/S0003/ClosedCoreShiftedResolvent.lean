import KiwiLean.S0003.QuadraticProximalResolvent
import KiwiLean.S0003.ShiftedEnergyMinimum
import KiwiLean.S0003.ClosedQuadraticDomain
/-! Construction from the actual original epigraph, not from an assumed
compact operator or an assumed representation of the form. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {B G : Set (H × ℝ)}

def QuadraticCore.effectiveEnergy (h:QuadraticCore B) : NonnegativeQuadraticEnergy h.domain where
  E:=fun v=>closedEnergy (closure B) (v:H)
  nn:=fun v=>h.closed.pos _ (h.attained v)
  hom:=h.energy_smul
  par:=fun u v=>by simpa only [Submodule.coe_add,Submodule.coe_sub,mul_add] using h.energy_par u v

theorem construct_closed_core_resolvent (h:QuadraticCore B)
    (sub:closure B⊆G) (nn:∀(u:H)(t:ℝ),(u,t)∈G→0≤t)
    (comp:∀a:ℝ,0≤a→IsCompact (closure {u:H|‖u‖≤a ∧ ∃s≤a,(u,s)∈G})):
    Nonempty (ActualShiftedResolvent h.effectiveEnergy) := by
  apply construct_proximal_resolvent
  · intro f
    obtain ⟨u,mem,least⟩:=true_shifted_subgraph_minimum G (closure B) sub isClosed_closure nn
      (subset_closure h.zero) comp f
    let x:h.domain:=⟨u,closedEnergy (closure B) u,mem⟩
    exact ⟨x,h.effectiveEnergy.weak_of_minimum f x (fun v=>least (v:H) v.property)⟩
  · refine ⟨_,comp 1 zero_le_one,?_⟩
    intro v norm E
    apply subset_closure
    exact ⟨norm,_,E,sub (h.attained v)⟩

#print axioms construct_closed_core_resolvent
end KiwiLean.S0003
