import KiwiLean.R406.VorosTotal
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Termwise differentiation gives a strictly positive phase velocity everywhere. -/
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

theorem velocity (t : ℝ) :
    ∃ v : ℝ, 0 < v ∧ HasDerivAt (total θ E) v t := by
  let d := fun i x => sin θ / (1 - 2*cos θ*(x/E i) + (x/E i)^2) * (1/E i)
  have D (i : ℕ) (x : ℝ) : HasDerivAt (fun y => arc θ (y/E i)) (d i x) x :=
    (arc_deriv p _).comp x ((hasDerivAt_id' x).div_const _)
  have a (i x) : 0 < d i x :=
    mul_pos (div_pos p (arc_pos p _)) (div_pos zero_lt_one (s.pos _))
  have b (i x) : ‖d i x‖ ≤ 1/sin θ * (E i)⁻¹ := by
    rw [norm_eq_abs,abs_of_pos (a i x)]
    unfold d
    rw [one_div (E i)]
    apply mul_le_mul_of_nonneg_right _ (inv_pos.mpr (s.pos _)).le
    rw [div_le_div_iff₀ (arc_pos p _) p]
    simpa [sq] using arc_floor θ (x/E i)
  have S := s.sum.mul_left (1/sin θ)
  have A : Summable (fun i => d i t) := Summable.of_norm_bounded S (fun i => b i t)
  exact ⟨_,A.tsum_pos (fun i => (a i t).le) 0 (a 0 t),
    hasDerivAt_tsum S D b (s.series p 0) t⟩

end Solution
end Voros
end KiwiLean.R406
