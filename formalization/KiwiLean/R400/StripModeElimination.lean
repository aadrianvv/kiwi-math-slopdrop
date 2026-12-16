import KiwiLean.R400.CyclicMajorant
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# R400 (5): remove the boundary and solve the signed two-mode system

The left and right interior vertical-line inequalities have two
unknowns, p_n and the conjugate of p_{-n}. Their linear combinations
have an ordinary limit as the line approaches the boundary. No
extension of the lift to the boundary is used. Eliminating the opposite
mode produces precisely the denominator `1 - r^4`.
-/

set_option autoImplicit false

open Complex Set Filter
open scoped Topology

namespace KiwiLean.R400.LaurentCauchy

noncomputable section

/-- After multiplying each original Fourier inequality by its small
exponential, isolate the first coefficient by a two-by-two elimination. -/
theorem oneMode_of_scaled_pair {r U V : ℝ} (rnonneg : 0 ≤ r) (rsmall : r < 1)
    {u v : ℂ} (plus : ‖u + ((r ^ 2 : ℝ) : ℂ) * v‖ ≤ U)
    (minus : ‖((r ^ 2 : ℝ) : ℂ) * u + v‖ ≤ V) :
    ‖u‖ ≤ (U + r ^ 2 * V) / (1 - r ^ 4) := by
  have den : 0 < 1 - r ^ 4 := sub_pos.mpr (pow_lt_one₀ rnonneg rsmall (by decide))
  let s : ℂ := ((r ^ 2 : ℝ) : ℂ)
  have elim : ((1 - r ^ 4 : ℝ) : ℂ) * u = (u + s * v) - s * (s * u + v) := by
    unfold s
    push_cast
    ring
  have tri := norm_sub_le (u + s * v) (s * (s * u + v))
  rw [← elim, norm_mul, Complex.norm_of_nonneg den.le, norm_mul,
    show ‖s‖ = r ^ 2 from Complex.norm_of_nonneg (sq_nonneg r)] at tri
  apply (le_div_iff₀ den).mpr
  rw [mul_comm]
  exact tri.trans (add_le_add plus (mul_le_mul_of_nonneg_left minus (sq_nonneg r)))

/-- Both signs are controlled; the signs exchange the two margins. -/
theorem signedModes_of_scaled_pair {r U V : ℝ} (rnonneg : 0 ≤ r) (rsmall : r < 1)
    {u v : ℂ} (plus : ‖u + ((r ^ 2 : ℝ) : ℂ) * v‖ ≤ U)
    (minus : ‖((r ^ 2 : ℝ) : ℂ) * u + v‖ ≤ V) :
    ‖u‖ ≤ (U + r ^ 2 * V) / (1 - r ^ 4) ∧
      ‖v‖ ≤ (V + r ^ 2 * U) / (1 - r ^ 4) := by
  refine ⟨oneMode_of_scaled_pair rnonneg rsmall plus minus, ?_⟩
  apply oneMode_of_scaled_pair rnonneg rsmall
  · simpa only [add_comm] using minus
  · simpa only [add_comm] using plus

/-- The small exponential appearing after scaling the two interior
vertical-line inequalities. -/
def modeRadius (n : ℕ) (x : ℝ) : ℝ := Real.exp (-(n : ℝ) * x)

private theorem boundary_le_of_interior {a : ℝ} (aPos : 0 < a) {F G : ℝ → ℝ}
    (left : ContinuousAt F a) (right : ContinuousAt G a)
    (ineq : ∀ x ∈ Set.Ioo 0 a, F x ≤ G x) : F a ≤ G a := by
  have : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, aPos⟩
  exact le_of_tendsto_of_tendsto left.continuousWithinAt right.continuousWithinAt
    (by filter_upwards [Ioo_mem_nhdsLT aPos] with x hx using ineq x hx)

/-- The exact symbolic sharp estimate used in (5) from the interior
Fourier margin inequalities. It applies with u = p_n and v the
conjugate of p_{-n}; no boundary value of the original function occurs. -/
theorem signedModes_of_interiorMargins {a b c : ℝ} (aPos : 0 < a)
    {n : ℕ} (nPos : 0 < n) {u v : ℂ}
    (plus : ∀ x ∈ Set.Ioo 0 a,
      ‖u + ((modeRadius n x ^ 2 : ℝ) : ℂ) * v‖ ≤ 2 * modeRadius n x * (b - x - c))
    (minus : ∀ x ∈ Set.Ioo 0 a,
      ‖((modeRadius n x ^ 2 : ℝ) : ℂ) * u + v‖ ≤ 2 * modeRadius n x * (b - x + c)) :
    let r := modeRadius n a
    ‖u‖ ≤ 2 * r * ((b-a-c) + (b-a+c) * r ^ 2) / (1-r ^ 4) ∧
      ‖v‖ ≤ 2 * r * ((b-a+c) + (b-a-c) * r ^ 2) / (1-r ^ 4) := by
  intro r
  have rPos : 0 < r := Real.exp_pos _
  have rSmall : r < 1 := by
    change Real.exp (-(n : ℝ) * a) < 1
    rw [Real.exp_lt_one_iff, neg_mul]
    exact neg_neg_of_pos (mul_pos (Nat.cast_pos.mpr nPos) aPos)
  have rContinuous : Continuous (modeRadius n) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have castContinuous : Continuous (fun x => ((modeRadius n x ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (rContinuous.pow 2)
  have atPlus : ‖u + ((r ^ 2 : ℝ) : ℂ) * v‖ ≤ 2 * r * (b - a - c) := by
    exact boundary_le_of_interior aPos
      (F := fun x => ‖u + ((modeRadius n x ^ 2 : ℝ) : ℂ) * v‖)
      (G := fun x => 2 * modeRadius n x * (b - x - c))
      (continuous_const.add (castContinuous.mul continuous_const)).norm.continuousAt
      ((continuous_const.mul rContinuous).mul
        ((continuous_const.sub continuous_id).sub continuous_const)).continuousAt plus
  have atMinus : ‖((r ^ 2 : ℝ) : ℂ) * u + v‖ ≤ 2 * r * (b - a + c) := by
    exact boundary_le_of_interior aPos
      (F := fun x => ‖((modeRadius n x ^ 2 : ℝ) : ℂ) * u + v‖)
      (G := fun x => 2 * modeRadius n x * (b - x + c))
      ((castContinuous.mul continuous_const).add continuous_const).norm.continuousAt
      ((continuous_const.mul rContinuous).mul
        ((continuous_const.sub continuous_id).add continuous_const)).continuousAt minus
  obtain ⟨hu, hv⟩ := signedModes_of_scaled_pair rPos.le rSmall atPlus atMinus
  constructor
  · convert hu using 1
    ring
  · convert hv using 1
    ring

end
end KiwiLean.R400.LaurentCauchy
