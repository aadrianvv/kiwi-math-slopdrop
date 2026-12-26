import KiwiLean.R406.VorosTotal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! The cosine of the shifted phase vanishes precisely at the prescribed positive roots. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros

open Fold
namespace Solution
variable {θ δ : ℝ} {E : ℕ → ℝ} (s : Solution (arc θ) δ E) (p : 0 < sin θ)
include s p

theorem level {t : ℝ} (tp : 0 ≤ t) (dl : δ ≤ π/5) :
    cos (total θ E t - δ) = 0 ↔ ∃ n, t = E n := by
  have H (i) : total θ E (E i) = target δ i := (s.eqn i).tsum_eq
  rw [Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨k,b⟩
    have q : 0 ≤ total θ E t :=
      (show total θ E 0 = 0 by simp [total,arc_zero]).symm.trans_le
        ((s.total_strict p).monotone tp)
    have kp : 0 ≤ k := by
      by_contra! h
      have l : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [Real.pi_pos]
    refine ⟨k.toNat,(s.total_strict p).injective ?_⟩
    have e : (k.toNat:ℝ) = k := by exact_mod_cast Int.toNat_of_nonneg kp
    rw [H,target,e]
    linarith
  rintro ⟨i,rfl⟩
  refine ⟨i,?_⟩
  rw [H,target]
  push_cast
  ring

end Solution
end Voros
end KiwiLean.R406
