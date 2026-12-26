import KiwiLean.R406.VorosPositive

/-! The phase remainder tends to zero along even cutoffs by reciprocal summability. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros

open Finset
namespace Limit
variable {ψ : ℝ → ℝ} {δ : ℝ} (T : Limit ψ δ)

theorem vanishing (k : Kernel ψ) :
    Tendsto (fun m : ℕ => target δ (2*m) * T.y (2*m)) atTop (𝓝 0) := by
  have t : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
    tendsto_atTop.2 fun i => (eventually_ge_atTop i).mono fun _ e => by omega
  have s := (T.summable k).hasSum.tendsto_sum_nat
  have S : Tendsto (fun m : ℕ => (m:ℝ) * T.y (2*m)) atTop (𝓝 0) := by
    refine squeeze_zero (fun m => mul_nonneg (Nat.cast_nonneg _) (T.nonneg _))
      (fun m => ?_) (show Tendsto (fun m => (∑ j ∈ range (2*m), T.y j) -
        ∑ j ∈ range m, T.y j) atTop (𝓝 0) by simpa [Function.comp_def] using (s.comp t).sub s)
    rw [←sum_range_add_sum_Ico _ (by omega : m ≤ 2*m),add_sub_cancel_left]
    have b := sum_le_sum (s:=Ico m (2*m)) (fun j hj => T.anti (mem_Ico.mp hj).2.le)
    simpa [show 2*m-m=m by omega] using b
  have v := ((T.summable k).tendsto_atTop_zero).comp t
  convert (S.const_mul (2*π)).add (v.const_mul (π/2+δ)) using 1
  · ext m
    simp only [Function.comp_apply,target,Nat.cast_mul,Nat.cast_ofNat]
    ring
  · simp

end Limit
end Voros
end KiwiLean.R406
