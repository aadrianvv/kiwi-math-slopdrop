import KiwiLean.R191.WeightedLaplace
import KiwiLean.R191.PolarSupport

/-! R191 §1: the sharp L² operator bound with the actual support function
of the compact container, in dimension d. Neither convexity nor a volume
normalization is needed for this part. -/

noncomputable section

open MeasureTheory Set Module Complex
open scoped RealInnerProductSpace Real

namespace KiwiLean.R191

variable {d : ℕ} {K : Set (Ambient d)}

private theorem toLp_two_norm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  apply Complex.ofReal_injective
  have eq : ((‖hf.toLp‖ ^ 2 : ℝ) : ℂ) = inner ℂ hf.toLp hf.toLp := by
    rw [Complex.ofReal_pow, inner_self_eq_norm_sq_to_K]
    rfl
  rw [eq, L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
  rfl

/-- R191 (3) in the Hilbert-space norm. The existence clause is the
square integrability of the concrete transform, not an operator hypothesis. -/
theorem weightedLaplace_bound {f : Ambient d → ℂ}
    (hd : 0 < d) (hK : IsCompact K) (hf : MemLp f 2 (volume.restrict K)) :
    ∃ hL : MemLp (weightedLaplace K (support K) f 1) 2,
      ‖hL.toLp‖ ≤ (2 * π) ^ ((d : ℝ) / 2) * ‖hf.toLp‖ := by
  have dim : finrank ℝ (Ambient d) = d := by simp [Ambient]
  obtain ⟨hL, he⟩ := weightedLaplace_sq (by rwa [dim]) hK (continuous_support hK)
    (fun _ hx => inner_le_support hK hx) hf
  refine ⟨hL, le_of_sq_le_sq ?_ (by positivity)⟩
  rw [dim] at he
  rw [toLp_two_norm_sq hL, mul_pow, toLp_two_norm_sq hf]
  have hpow : ((2 * π) ^ ((d : ℝ) / 2)) ^ 2 = (2 * π) ^ d := by
    rw [← Real.rpow_mul_natCast (by positivity), Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num),
      Real.rpow_natCast]
  rwa [hpow]

/-- Real formulation of the transform for the Gram kernel in (4). -/
def capLaplace (K : Set (Ambient d)) (f : Ambient d → ℝ) (ξ : Ambient d) : ℝ :=
  ∫ x in K, Real.exp (⟪x, ξ⟫ - support K ξ) * f x

theorem capLaplace_nonneg {f : Ambient d → ℝ} (hf : ∀ x, 0 ≤ f x) (ξ : Ambient d) :
    0 ≤ capLaplace K f ξ :=
  integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (hf x)

theorem capLaplace_sq {f : Ambient d → ℝ}
    (hd : 0 < d) (hK : IsCompact K) (hf : MemLp f 2 (volume.restrict K)) :
    MemLp (capLaplace K f) 2 ∧
      (∫ ξ, capLaplace K f ξ ^ 2) ≤ (2 * π) ^ d * ∫ x in K, f x ^ 2 := by
  have dim : finrank ℝ (Ambient d) = d := by simp [Ambient]
  have bound := weightedLaplace_real_sq (by rwa [dim]) hK
    (continuous_support hK) (fun _ hx => inner_le_support hK hx) hf
  rw [dim] at bound
  exact bound

#print axioms weightedLaplace_bound
#print axioms capLaplace_sq

end KiwiLean.R191
