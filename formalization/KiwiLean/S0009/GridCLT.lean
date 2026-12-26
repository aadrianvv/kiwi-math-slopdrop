import KiwiLean.S0009.GridProduct
import KiwiLean.S0009.GridPrefix

/-! Open-event lower semicontinuity for walk samples on a fixed Brownian time grid. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal


open Grid

theorem grid_clt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (B : IsBrownianReal X P)
    {μ : Measure Path} [IsProbabilityMeasure μ] (S : Simple μ)
    {K : ℕ} (kp : 0 < K) {U : Set (Fin K → ℝ)} (hu : IsOpen U)
    {c : ℝ} (lt : c < P.real {ω | (fun i : Fin K => X (i.val / (K:ℝ≥0)) ω) ∈ U}) :
    ∀ᶠ m : ℕ in atTop, c < μ.real {w | (fun i : Fin K =>
      (position w (i.val * m) : ℝ) / √(↑(K*m:ℕ):ℝ)) ∈ U} := by
  have E : P.real {ω | (fun i : Fin K => X (i.val / (K:ℝ≥0)) ω) ∈ U} =
      P.real {ω | (fun i : Fin K => increment X i ω) ∈ rebuild ⁻¹' U} := by
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [B.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hw
    apply propext
    change _ ↔ rebuild (fun i : Fin K => increment X i ω) ∈ U
    rw [rebuild_brownian kp hw]
  rw [E] at lt
  filter_upwards [increment_open B S (hu.preimage continuous_rebuild) lt] with m h
  simpa only [mem_preimage, rebuild_walk] using h

#print axioms grid_clt

end KiwiLean.S0009
