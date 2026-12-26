import KiwiLean.R406.FactorFlat
import KiwiLean.R406.FactorLift
import KiwiLean.R406.FactorLevels

/-! Simplicity and the quantization rule for positive zeros of the pentagon equation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace PositiveProduct
variable {g : ℂ → ℂ} {E : ℕ → ℝ} (P : PositiveProduct g E) (h : Pentagon g)
include P h

theorem simple (d : Differentiable ℂ g) : StrictMono E := by
  refine P.mono.strictMono_of_injective ?_
  intro i j e
  by_contra ne
  have z : g (E i) = 0 := (P.root_iff h _).mpr ⟨i,rfl⟩
  have one : g (conj ω * E i) = 1 := by
    rw [h.one_iff]; left; rwa [←mul_assoc,ω_mul_conj,one_mul]
  have D := P.lower_flat h ne e d
  have L := D.clog_real (by rw [one];exact Complex.one_mem_slitPlane)
  have im : HasDerivAt (fun t : ℝ => (Complex.log (g (conj ω * t))).im) 0 (E i) := by
    simpa using! Complex.imCLM.hasFDerivAt.comp_hasDerivAt (E i) L
  have a := (im.congr_of_eventuallyEq (P.log_lift h z (P.pos i).le).symm).add_const
    (angleSum E (E i))
  exact P.angle_not_flat (E i) (by simpa using! a)

theorem quantization (d : Differentiable ℂ g) :
    g 0 = ↑(-(1+Real.sqrt 5)/2 : ℝ) ∧ StrictMono E ∧
      ∀ n : ℕ, HasSum (fun j => phase (E n / E j)) ((2*(n:ℝ)+1)*Real.pi) := by
  refine ⟨P.origin_value h, P.simple h d,fun n => ?_⟩
  have fz : angleSum E 0 = 0 := by simp [angleSum,phase_zero]
  have eq := enumerate_odd_pi P.pos (P.simple h d)
    (continuous_phase_sum P.pos P.summable) fz P.angle_strict
  have hits : ∀ t : ℝ, 0 ≤ t →
      ((∃ i, t = E i) ↔ ∃ k : ℕ, angleSum E t = (2 * (k:ℝ) + 1) * π) := by
    intro t ht
    have pos := P.angle_strict.monotone ht
    rw [fz] at pos
    rw [←odd_pi_iff pos,←P.root_angle h ht,P.root_iff h]
    simp
  rw [←eq hits n]
  exact (phase_summable P.pos P.summable _).hasSum

#print axioms quantization
end PositiveProduct
end KiwiLean.R406
