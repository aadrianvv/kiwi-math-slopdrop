import KiwiLean.S0003.ClosedPairedHeights
/-! An actual effective domain for a killed or unrestricted quadratic form.
No constant function, spectral resolution, or prior closed-form
identification is required. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure QuadraticCore (G:Set (V×ℝ)):Prop where
  zero : ((0:V),(0:ℝ))∈G
  pos : ∀z∈G,0≤z.2
  smul : ∀c:ℝ,MapsTo (fun z:V×ℝ => (c • z.1,c^2*z.2)) G G
  par : PairedHeights G

namespace QuadraticCore
variable {G:Set (V×ℝ)} (h:QuadraticCore G)
include h

theorem closed : QuadraticCore (closure G):=by
  refine ⟨subset_closure h.zero,?_,fun c=>(h.smul c).closure (by fun_prop),
    paired_heights_closure h.pos h.par⟩
  exact fun _ hz=>closure_minimal (s:=G) (t:={z:V×ℝ|0≤z.2}) h.pos
    (isClosed_le continuous_const continuous_snd) hz

def domain :Submodule ℝ V where
  carrier:={u|(energyFiber (closure G) u).Nonempty}
  zero_mem':=⟨0,h.closed.zero⟩
  add_mem':=by
    rintro u v ⟨s,hs⟩ ⟨t,ht⟩
    obtain ⟨p,_,hp,_,_⟩:=h.closed.par _ hs _ ht
    exact ⟨p,hp⟩
  smul_mem':=by
    rintro c u ⟨s,hs⟩
    exact ⟨c^2*s,h.closed.smul c hs⟩

theorem attained (u:h.domain):
    ((u:V),closedEnergy (closure G) (u:V))∈closure G:=
  closedEnergy_mem _ isClosed_closure (fun _ _ hz=>h.closed.pos _ hz) _ u.property

theorem energy_smul (c:ℝ) (u:h.domain):
    closedEnergy (closure G) (c • (u:V))=c^2*closedEnergy (closure G) (u:V):=by
  let Q:=closedEnergy (closure G)
  have lower (x:V) (t:ℝ) (ht:(x,t)∈closure G):Q x≤t:=
    csInf_le (show BddBelow (energyFiber (closure G) x) from ⟨0,fun _ hz=>h.closed.pos _ hz⟩) ht
  have up (s:ℝ) (x:h.domain):Q (s • (x:V))≤s^2*Q x:=
    lower _ _ (h.closed.smul s (h.attained x))
  refine le_antisymm (up c u) ?_
  by_cases z:c=0
  · subst c
    simpa only [Submodule.coe_zero,zero_smul,zero_pow (by decide : 2≠0),zero_mul] using
      h.closed.pos _ (h.attained (0:h.domain))
  have dn:=up c⁻¹ (c • u)
  change Q (c⁻¹ • (c • (u:V)))≤(c⁻¹)^2*Q (c • (u:V)) at dn
  rw [inv_smul_smul₀ z,inv_pow,inv_mul_eq_div,le_div_iff₀ (sq_pos_of_ne_zero z)] at dn
  simpa only [Q,mul_comm] using dn

theorem energy_par (u v:h.domain):
    closedEnergy (closure G) ((u:V)+(v:V))+closedEnergy (closure G) ((u:V)-(v:V))=
    2*(closedEnergy (closure G) (u:V)+closedEnergy (closure G) (v:V)):=by
  apply closed_paired_energy_eq h.pos h.par _ _ _ u.property v.property
  intro z hz
  change ((1/2:ℝ) • z.1,z.2/4)∈G
  rw [show z.2/4=(1/2:ℝ)^2*z.2 by ring]
  exact h.smul (1/2:ℝ) hz

end QuadraticCore
#print axioms QuadraticCore.closed
#print axioms QuadraticCore.energy_smul
#print axioms QuadraticCore.energy_par
end KiwiLean.S0003

