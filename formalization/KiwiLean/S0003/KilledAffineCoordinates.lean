import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel
/-! Honest affine enlargement of the killed L² domain: provided a
constant does not vanish on the obstacle, there is a unique decomposition
c·1+u with u in the killed domain. Both coordinates are algebraically
linear in the ambient L² representation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set
variable {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

def killedAffineSpace (K:Submodule ℝ H) (one:H) :Submodule ℝ H where
  carrier:={x:H|∃c:ℝ,∃u∈K,x=c • one+u}
  zero_mem':=⟨0,0,K.zero_mem,by simp⟩
  add_mem':=by
    rintro x y ⟨c,u,hu,rfl⟩ ⟨d,v,hv,rfl⟩
    exact ⟨c+d,u+v,K.add_mem hu hv,by rw [add_smul];abel⟩
  smul_mem':=by
    rintro c x ⟨d,v,hv,rfl⟩
    exact ⟨c*d,c • v,K.smul_mem c hv,by rw [smul_add,smul_smul]⟩

namespace killedAffineSpace
variable {K:Submodule ℝ H} {one:H}

theorem unique_const (apart:one∉K) {c d:ℝ} {u v:H} (hu:u∈K) (hv:v∈K)
    (eq:c • one+u=d • one+v):c=d:=by
  by_contra neq
  have mul:(c-d) • one=v-u:=by
    rw [sub_smul,sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm v (d • one)] using eq
  have h:(c-d) • one∈K:=mul ▸ K.sub_mem hv hu
  have q:=K.smul_mem (c-d)⁻¹ h
  rw [inv_smul_smul₀ (sub_ne_zero.mpr neq)] at q
  exact apart q

def coeff (x:killedAffineSpace K one):ℝ:=Classical.choose x.property

theorem residual_mem (x:killedAffineSpace K one): (x:H)-coeff x • one∈K:=by
  obtain ⟨v,hv,eq⟩:=Classical.choose_spec x.property
  change (x:H)=coeff x • one+v at eq
  rwa [eq,add_comm,add_sub_cancel_right]

def residual (x:killedAffineSpace K one):K:=⟨(x:H)-coeff x • one,residual_mem x⟩

theorem decompose (x:killedAffineSpace K one): (x:H)=coeff x • one+(residual x:H):=by
  change (x:H)=coeff x • one+((x:H)-coeff x • one)
  abel

theorem identified (apart:one∉K) (x:killedAffineSpace K one) {c:ℝ} {u:H} (hu:u∈K)
    (eq:(x:H)=c • one+u):coeff x=c ∧ (residual x:H)=u:=by
  have h:=unique_const apart (residual x).property hu ((decompose x).symm.trans eq)
  refine ⟨h,?_⟩
  change (x:H)-coeff x • one=u
  rw [h,eq,add_comm,add_sub_cancel_right]

def residueLinear (apart:one∉K): killedAffineSpace K one→ₗ[ℝ]K where
  toFun:=residual
  map_add':=by
    intro x y
    apply Subtype.ext
    apply (identified apart (x+y) (K.add_mem (residual x).property (residual y).property) (c:=coeff x+coeff y) ?_).2
    change (x:H)+(y:H)=_
    conv_lhs => rw [decompose x,decompose y]
    rw [add_smul]
    abel
  map_smul':=by
    intro c x
    apply Subtype.ext
    apply (identified apart (c • x) (K.smul_mem c (residual x).property) (c:=c*coeff x) ?_).2
    change c • (x:H)=_
    conv_lhs => rw [decompose x]
    rw [smul_add,smul_smul]

def constant (K:Submodule ℝ H) (one:H): killedAffineSpace K one :=
  ⟨one,1,0,K.zero_mem,by simp⟩

def includeKilled (one:H) (u:K): killedAffineSpace K one :=
  ⟨(u:H),0,(u:H),u.property,by simp⟩

theorem residue_constant (apart:one∉K):
    residueLinear apart (constant K one)=0:=by
  apply Subtype.ext
  exact (identified apart _ K.zero_mem (c:=1) (by change one=1 • one+0;simp)).2

theorem residue_killed (apart:one∉K) (u:K):
    residueLinear apart (includeKilled one u)=u:=by
  apply Subtype.ext
  exact (identified apart _ u.property (c:=0) (by change (u:H)=0 • one+(u:H);simp)).2

end killedAffineSpace
#print axioms killedAffineSpace.unique_const
#print axioms killedAffineSpace.decompose
#print axioms killedAffineSpace.residueLinear
#print axioms killedAffineSpace.residue_killed
end KiwiLean.S0003
