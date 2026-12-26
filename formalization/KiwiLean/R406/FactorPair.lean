import KiwiLean.R406.FactorAtZero

/-! Remove both members of the nearest conjugate pair and retain real symmetry. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Complex
open scoped Topology

open scoped ComplexConjugate

namespace Fold

theorem linear_factor {f : ℂ → ℂ} (d : Differentiable ℂ f) {w : ℂ} (p : w ≠ 0)
    (e : f w = 0) : ∃ k : ℂ → ℂ, Differentiable ℂ k ∧ ∀ z, f z = (1-z/w)*k z := by
  have ds := differentiableOn_univ.mp ((differentiableOn_dslope
    (Filter.univ_mem : Set.univ ∈ 𝓝 w)).2 d.differentiableOn)
  refine ⟨fun z => -w * dslope f w z,ds.const_mul _,fun z => ?_⟩
  have b := sub_smul_dslope f w z
  rw [e,sub_zero,smul_eq_mul] at b
  rw [←b,←mul_assoc]
  congr 1
  field_simp
  ring

def pair (w z : ℂ) := (1-z/w) * (1-z/conj w)

theorem split_pair {f : ℂ → ℂ} (d : Differentiable ℂ f) (s : ∀ z, f (conj z) = conj (f z))
    {w : ℂ} (p : w ≠ 0) (n : conj w ≠ w) (e : f w = 0) :
    ∃ k : ℂ → ℂ, Differentiable ℂ k ∧ (∀ z, f z = pair w z * k z) ∧
      ∀ z, k (conj z) = conj (k z) := by
  obtain ⟨h,dh,eh⟩ := linear_factor d p e
  have t : h (conj w) = 0 := by
    have a := s w
    rw [e,map_zero,eh] at a
    refine (mul_eq_zero.mp a).resolve_left ?_
    rwa [sub_eq_zero,eq_comm,div_eq_iff p,one_mul]
  obtain ⟨k,dk,ek⟩ := linear_factor dh (by simpa using p : conj w ≠ 0) t
  have E : ∀ z, f z = pair w z * k z := by
    intro z; rw [eh,ek,pair,mul_assoc]
  refine ⟨k,dk,E,transfer_symmetry dk.continuous (P := pair w) (by unfold pair;fun_prop)
    ⟨0,by simp [pair]⟩ s ?_ E⟩
  intro z
  simp [pair,mul_comm]

end Fold
end KiwiLean.R406
