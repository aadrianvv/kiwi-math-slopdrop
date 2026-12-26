import KiwiLean.R406.VorosSolve
import KiwiLean.R406.VorosPolar
import KiwiLean.R406.VorosKernel
import KiwiLean.R406.FactorCanonical

/-! The increasing phase of the product on the lower ray is the sum of the individual factor phases. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros

open Fold
def total (θ : ℝ) (E : ℕ → ℝ) (t : ℝ) := ∑' i, arc θ (t / E i)

namespace Solution
variable {θ δ : ℝ} {E : ℕ → ℝ} (s : Solution (arc θ) δ E) (p : 0 < sin θ)
include s p

theorem series (t : ℝ) : Summable (fun i => arc θ (t / E i)) := by
  refine Summable.of_norm_bounded (s.sum.mul_left (1/sin θ * |t|)) (fun i => ?_)
  apply (arc_norm p _).trans
  rw [abs_div,abs_of_pos (s.pos i),←mul_div_assoc,div_eq_mul_inv _ (E i)]

theorem phase_product (t : ℝ) : canonical E (rot (-θ) * t) =
    ↑‖canonical E (rot (-θ) * t)‖ * rot (total θ E t) := by
  rw [rot_neg]
  have B := canonical_prod s.pos s.sum (conj (rot θ) * t)
  have L := Complex.hasSum_ofReal.mpr (s.series p t).hasSum
  have M := (L.mul_right Complex.I).cexp
  have N := B.norm.map Complex.ofRealHom Complex.continuous_ofReal
  apply B.unique
  refine (N.mul M).congr_fun fun i => ?_
  simp only [Function.comp_apply,Complex.ofRealHom_eq_coe]
  simpa [mul_div_assoc] using (single_polar p (t/E i))

theorem total_gain {x y : ℝ} (h : x ≤ y) :
    arc θ (y / E 0) - arc θ (x / E 0) ≤ total θ E y - total θ E x := by
  have D := (s.series p y).sub (s.series p x)
  have bd := D.le_tsum 0 (fun i _ => sub_nonneg.mpr ((arc_strict p).monotone
    (div_le_div_of_nonneg_right h (s.pos i).le)))
  rwa [Summable.tsum_sub (s.series p y) (s.series p x)] at bd

theorem total_strict : StrictMono (total θ E) := by
  intro x y l
  have a := s.total_gain p l.le
  linarith [arc_strict p (div_lt_div_of_pos_right l (s.pos 0))]

end Solution
end Voros
end KiwiLean.R406
