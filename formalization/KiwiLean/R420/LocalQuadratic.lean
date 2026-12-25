module

public import KiwiLean.R420.Quadrics
import Mathlib.Topology.Algebra.Field
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-! # Polarizing a local identity over affine base points

The multiplication law is initially known only near one interior origin.
For homogeneous quadratic identities this is enough to recover every
mixed coefficient, including at a pair of boundary vertices. -/
public section
noncomputable section
namespace KiwiLean.R420.Origin
open Set Filter Topology
set_option autoImplicit false

variable {ι T : Type*} [AddCommGroup T] [Module ℝ T]
local notation "U" => ℝ × (ι → ℝ)

theorem local_quadratic (F : U →ₗ[ℝ] U →ₗ[ℝ] T) {o : ι → ℝ}
    (near : ∀ᶠ u in 𝓝 o, F (1,u) (1,u) = 0) (v w : U) : F v w + F w v = 0 := by
  let a : U := (1,o)
  have diag (b : U) : F b b = 0 := by
    have line : Tendsto (fun t : ℝ => (1 + t*b.1)⁻¹ • (o + t • b.2)) (𝓝 0) (𝓝 o) := by
      have e : Tendsto (fun t : ℝ => 1 + t*b.1) (𝓝 0) (𝓝 1) := by
        simpa using (show Continuous (fun t : ℝ => 1 + t*b.1) by fun_prop).tendsto 0
      have d : Tendsto (fun t : ℝ => o + t • b.2) (𝓝 0) (𝓝 o) := by
        simpa using (show Continuous (fun t : ℝ => o + t • b.2) by fun_prop).tendsto 0
      simpa using (e.inv₀ one_ne_zero).smul d
    have ev : ∀ᶠ t : ℝ in 𝓝 0, F (a + t • b) (a + t • b) = 0 := by
      have nz : ∀ᶠ t : ℝ in 𝓝 0, 1 + t*b.1 ≠ 0 :=
        (show Continuous (fun t : ℝ => 1 + t*b.1) by fun_prop).continuousAt.eventually_ne
          (by simp)
      filter_upwards [line.eventually near,nz] with t ht z
      have eq : a + t • b = (1 + t*b.1) • ((1:ℝ),(1 + t*b.1)⁻¹ • (o + t • b.2)) := by
        ext <;> simp [a,smul_inv_smul₀ z]
      rw [eq,map_smul,map_smul,LinearMap.smul_apply,ht,smul_zero,smul_zero]
    have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using continuous_neg.tendsto (0 : ℝ)
    obtain ⟨t,⟨h,g⟩,nz⟩ := (((ev.and (neg.eventually ev)).filter_mono
      nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ t : ℝ in 𝓝[≠] 0,
        (F (a + t • b) (a + t • b) = 0 ∧ F (a + -t • b) (a + -t • b) = 0) ∧ t ≠ 0).exists
    have z : F a a = 0 := near.self_of_nhds
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,z] at h g
    have h2 : (2*t^2) • F b b = 0 := by
      linear_combination (norm := module) h + g
    have ne : 2*t^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ nz)
    rw [← inv_smul_smul₀ ne (F b b), h2, smul_zero]
  simpa only [map_add,LinearMap.add_apply,diag,zero_add,add_zero] using diag (w+v)

#print axioms local_quadratic
end KiwiLean.R420.Origin
