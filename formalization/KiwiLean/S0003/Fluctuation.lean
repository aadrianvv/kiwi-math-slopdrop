import KiwiLean.S0003.CenterShift
import KiwiLean.S0003.FirstPassage

/-! Fluctuations for the infimum of all covering times in either convention. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology

variable {M Ω ι α : Type*} [PseudoMetricSpace M] [MeasurableSpace Ω] [LinearOrder α]
  {P : ι → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
  {X : ι → Ω → ℝ → M} {r a : ι → ℝ} {l : Filter ι} {d : ℕ} {A : ℝ}

def fluctuation (d : ℕ) (A : ℝ) (X : Ω → ℝ → M) (r a : ℝ) (strict : Bool) (w : Ω) :=
  a * sInf (times X r strict w) - center d A r

def gumbelCDF (x : ℝ) := exp (-exp (-x))

theorem gumbel_limit (hd : 0 < d) (hr : Tendsto r l (𝓝[>] 0)) (scale : ∀ᶠ i in l, 0 < a i)
    (test : ∀ x : ℝ, Tested α P X (fun i => (center d A (r i) + x) / a i) r l (exp (-x)))
    (strict : Bool)
    (finite : ∀ᶠ i in l, ∀ᵐ w ∂P i, (times (X i) (r i) strict w).Nonempty) (x : ℝ) :
    Tendsto (fun i => (P i).real {w | fluctuation d A (X i) (r i) (a i) strict w ≤ x}) l
      (𝓝 (gumbelCDF x)) := by
  refine (passage_limit scale (center_large hd hr A) test strict x).congr' ?_
  filter_upwards [scale,finite] with i hi h
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [h] with w hw
  apply propext
  rw [passage_iff hw, le_div_iff₀ hi]
  change _ ↔ a i * sInf (times (X i) (r i) strict w) - center d A (r i) ≤ x
  constructor <;> intro e <;> linarith

#print axioms gumbel_limit

end KiwiLean.S0003
