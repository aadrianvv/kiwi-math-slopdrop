import KiwiLean.R406.VorosSolve
import KiwiLean.R406.FactorCanonical

/-! Separating one factor of the canonical product proves simplicity at every marked root. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros

open Fold
namespace Solution
variable {ψ : ℝ → ℝ} {δ : ℝ} {E : ℕ → ℝ} (s : Solution ψ δ E)
include s

theorem simple (i : ℕ) :
    ∃ h : ℂ → ℂ, Differentiable ℂ h ∧ h (E i) ≠ 0 ∧
      ∀ z, canonical E z = (z - E i) * h z := by
  let σ := Equiv.swap 0 i
  have e : σ 0 = i := Equiv.swap_apply_left _ _
  let Y := fun j : ℕ => E (σ (j+1))
  have p (j : ℕ) : 0 < Y j := s.pos _
  have B : Summable (fun j => (Y j)⁻¹) :=
    s.sum.comp_injective (σ.injective.comp (fun _ _ h => Nat.succ.inj h))
  have no : canonical Y (E i) ≠ 0 := by
    intro b
    obtain ⟨j,h⟩ := canonical_root p B b
    have H := s.mono.injective (Complex.ofReal_injective h)
    exact (Nat.succ_ne_zero j) (σ.injective (H.symm.trans e.symm))
  let a := (E i : ℂ)
  have n : a ≠ 0 := Complex.ofReal_ne_zero.mpr (s.pos i).ne'
  refine ⟨fun z => -(canonical Y z / a),(canonical_entire p B).div_const a |>.neg,
    neg_ne_zero.mpr (div_ne_zero no n),fun z => ?_⟩
  let f := fun j => 1-z/(E j:ℂ)
  have m : Multipliable (fun j : ℕ => f (σ (j+1))) := (canonical_prod p B z).multipliable
  have A : canonical E z = (1-z/a) * canonical Y z := by
    exact (σ.tprod_eq f).symm.trans ((tprod_eq_zero_mul' (f:=fun j => f (σ j)) m).trans
      (by rw [e];rfl))
  rw [A]
  change _ = (z-a) * _
  field_simp
  ring

theorem root (i : ℕ) : canonical E (E i) = 0 := by
  obtain ⟨_,_,_,h⟩ := s.simple i
  rw [h,sub_self,zero_mul]

theorem many : Set.Infinite {z | canonical E z = 0} :=
  (Set.infinite_range_of_injective (Complex.ofReal_injective.comp s.mono.injective)).mono
    (by rintro _ ⟨i,rfl⟩;exact s.root i)

end Solution
end Voros
end KiwiLean.R406
