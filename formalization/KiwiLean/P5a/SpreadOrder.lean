import KiwiLean.P5a.LaunchOrder
import KiwiLean.P5a.RecordSelector

/-! # Exact order in the spread-out case

Only finite positive variance, centering, and a nonzero absolutely
continuous part of some convolution power are required. The second
statement includes tightness in both directions and the almost-sure
limit of the logarithmic exponent. -/

namespace KiwiLean.P5a.Renewal
open MeasureTheory Filter Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

theorem spread_out_order (hx : CenteredWalk X μ)
    (hs : ∃ k : ℕ, 0 < k ∧ HasACPart (μ.map (fun ω => walk (sample X ω) k))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * √n * (log n)^(3/4:ℝ) ≤ meanLis X μ n ∧
      meanLis X μ n ≤ C * √n * (log n)^(3/4:ℝ) :=
  spread_out_order_of_rows Replay.selector hx hs

theorem spread_out_rates (hx : CenteredWalk X μ)
    (hs : ∃ k : ℕ, 0 < k ∧ HasACPart (μ.map (fun ω => walk (sample X ω) k))) :
    PowerRates X μ (3/4) :=
  spread_out_rates_of_rows Replay.selector hx hs

/-- In particular, no regularity or boundedness of the density is needed. -/
theorem density_rates (hx : CenteredWalk X μ) (ha : μ.map (X 0) ≪ volume) :
    PowerRates X μ (3/4) := by
  have : IsProbabilityMeasure μ := hx.indep.isProbabilityMeasure
  have : IsProbabilityMeasure (μ.map (X 0)) :=
    (Measure.isProbabilityMeasure_map_iff (hx.meas 0).aemeasurable).mpr inferInstance
  refine spread_out_rates hx ⟨1,by decide,?_⟩
  have he : (fun ω => walk (sample X ω) 1) = X 0 := by
    funext ω
    simp [walk,sample]
  rw [he]
  exact ⟨_,le_rfl,NeZero.ne _,ha⟩

#print axioms density_rates
#print axioms spread_out_order
#print axioms spread_out_rates
end KiwiLean.P5a.Renewal
