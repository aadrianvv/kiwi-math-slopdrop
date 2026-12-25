import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-! Hodge--Riemann for a graded algebra whose homogeneous pieces have
dimension at most one, the initial simplex case. -/
noncomputable section
namespace KiwiLean.R420.Wall
open Module
set_option autoImplicit false
variable {A : Type*} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {U : Submodule ℝ A} {l : A} {tr : A →ₗ[ℝ] ℝ} {d : ℕ}

theorem rank_one_primitive (hl : l∈U) (vol : 0 < tr (l^d))
    (dim : ∀ i≤d, finrank ℝ (U^i : Submodule ℝ A) ≤ 1)
    {i r : ℕ} (size : i+i+r=d) {a : A} (ha : a∈U^i)
    (prim : l^(r+1)*a=0) (nz : a≠0) :
    0 < (-1:ℝ)^i * tr (l^r*a*a) := by
  have pow_ne (k : ℕ) (hk : k≤d) : l^k≠0 := by
    intro z
    have eq : l^d=l^k*l^(d-k) := by rw [← pow_add,Nat.add_sub_of_le hk]
    rw [eq,z,zero_mul,map_zero] at vol
    exact (lt_irrefl _ vol)
  have sub : ℝ ∙ l^i ≤ U^i := by
    apply Submodule.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact U.pow_mem_pow hl i
  have low := Submodule.finrank_mono sub
  rw [finrank_span_singleton (pow_ne i (by omega))] at low
  have rank : finrank ℝ (U^i : Submodule ℝ A)=1 := by
    have high := dim i (by omega)
    omega
  have eq := eq_span_singleton_of_mem_of_finrank_eq_one rank (U.pow_mem_pow hl i) (pow_ne i (by omega))
  rw [eq] at ha
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp ha
  have cn : c≠0 := fun h => nz (by rw [h,zero_smul])
  by_cases z : i=0
  · subst i
    have rd : r=d := by omega
    subst r
    simp only [pow_zero,one_mul]
    have e : l^d * (c • (1:A)) * (c • 1) = (c*c) • l^d := by
      simp only [mul_smul_comm,mul_one,smul_smul]
    rw [e,map_smul,smul_eq_mul]
    exact mul_pos (mul_self_pos.mpr cn) vol
  exfalso
  rw [mul_smul_comm,← pow_add] at prim
  have nd : r+1+i≤d := by omega
  exact (smul_ne_zero cn (pow_ne _ nd)) prim

#print axioms rank_one_primitive
end KiwiLean.R420.Wall
