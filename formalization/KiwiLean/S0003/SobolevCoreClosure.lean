import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Tactic
/-! An actual form domain inside ambient L², rather than a fictitious finite
energy on the entirety of L². The effective domain of the lower-relaxed
smooth-core epigraph is linear. Energy is quadratically homogeneous and
invariant under subtracting from one, with no closability postulated
for this variational relaxation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set
variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

structure CoreEpigraph (G:Set (V×ℝ)) (one:V) : Prop where
  zero : ((0:V),(0:ℝ))∈G
  nn : ∀z∈G,0≤z.2
  smul : ∀c:ℝ,MapsTo (fun z:V×ℝ=>(c • z.1,c^2*z.2)) G G
  shift : MapsTo (fun z:V×ℝ=>(one-z.1,z.2)) G G
  plus : MapsTo (fun z:(V×ℝ)×(V×ℝ)=>(z.1.1+z.2.1,2*(z.1.2+z.2.2))) (G×ˢG) G

namespace CoreEpigraph
variable {G:Set (V×ℝ)} {one:V} (h:CoreEpigraph G one)
include h

theorem closed_rules : CoreEpigraph (closure G) one:=by
  refine ⟨subset_closure h.zero,?_,fun c=>(h.smul c).closure (by fun_prop),
    h.shift.closure (by fun_prop),?_⟩
  · intro z hz
    exact (closure_minimal (s:=G) (t:={z:V×ℝ|0≤z.2}) (fun z hZ=>h.nn z hZ)
      (isClosed_le continuous_const continuous_snd)) hz
  · simpa only [closure_prod_eq] using h.plus.closure (by fun_prop)

def domain :Submodule ℝ V where
  carrier:={v|∃t:ℝ,(v,t)∈closure G}
  zero_mem':=⟨0,h.closed_rules.zero⟩
  add_mem':=by
    rintro a b ⟨s,hs⟩ ⟨t,ht⟩
    exact ⟨2*(s+t),h.closed_rules.plus (show ((a,s),(b,t))∈closure G×ˢclosure G from ⟨hs,ht⟩)⟩
  smul_mem':=by
    rintro c a ⟨s,hs⟩
    exact ⟨c^2*s,h.closed_rules.smul c hs⟩

theorem has_one :one∈h.domain:=by
  have H:=h.closed_rules.shift h.closed_rules.zero
  exact ⟨0,by simpa only [sub_zero] using H⟩

def energy (_h:CoreEpigraph G one) (u:V):ℝ:=sInf {t:ℝ|(u,t)∈closure G}

theorem energy_nn (u:h.domain):0≤h.energy u:=by
  apply le_csInf u.property
  exact fun t ht=>h.closed_rules.nn _ ht

theorem energy_le (u:V) (t:ℝ) (ht:(u,t)∈closure G):h.energy u≤t:=
  csInf_le ⟨0,fun _ hu=>h.closed_rules.nn _ hu⟩ ht

theorem energy_zero :h.energy 0=0:=
  le_antisymm (h.energy_le _ _ h.closed_rules.zero) (h.energy_nn 0)

theorem energy_one_minus (u:h.domain):h.energy (one-u)=h.energy u:=by
  have cmp (v:h.domain):h.energy (one-v)≤h.energy v:=by
    apply le_csInf v.property
    intro t ht
    exact h.energy_le _ _ (h.closed_rules.shift ht)
  let v:h.domain:=⟨one-u,h.domain.sub_mem h.has_one u.property⟩
  exact le_antisymm (cmp u) (by simpa only [v,sub_sub_cancel] using cmp v)

theorem energy_smul (c:ℝ) (u:h.domain):h.energy (c • (u:V))=c^2*h.energy u:=by
  by_cases hc:c=0
  · simp [hc,h.energy_zero]
  have upper (a:ℝ) (ha:a≠0) (v:h.domain):h.energy (a • (v:V))≤a^2*h.energy v:=by
    rw [mul_comm,←div_le_iff₀ (sq_pos_of_ne_zero ha)]
    apply le_csInf v.property
    intro t ht
    apply (div_le_iff₀ (sq_pos_of_ne_zero ha)).mpr
    simpa only [mul_comm] using h.energy_le _ _ (h.closed_rules.smul a ht)
  have rev:=upper c⁻¹ (inv_ne_zero hc) (c • u)
  change h.energy (c⁻¹ • (c • (u:V)))≤(c⁻¹)^2*h.energy (c • (u:V)) at rev
  rw [inv_smul_smul₀ hc,inv_pow,inv_mul_eq_div,le_div_iff₀ (sq_pos_of_ne_zero hc)] at rev
  exact le_antisymm (upper c hc u) (by simpa only [mul_comm] using rev)

end CoreEpigraph
#print axioms CoreEpigraph.closed_rules
#print axioms CoreEpigraph.energy_one_minus
#print axioms CoreEpigraph.energy_smul
end KiwiLean.S0003
