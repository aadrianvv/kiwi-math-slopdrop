import KiwiLean.P5a.LaunchSharp
import KiwiLean.P5a.PowerRates

namespace KiwiLean.P5a.Renewal
open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

theorem spread_out_rates_of_rows (h : Replay.HasRows) (hx : CenteredWalk X μ)
    (hs : ∃ k : ℕ, 0 < k ∧ HasACPart (μ.map (fun ω => walk (sample X ω) k))) :
    PowerRates X μ (3/4) :=
  hx.toIID.tails_of_power_order (spread_out_order_of_rows h hx hs)

#print axioms spread_out_rates_of_rows
end KiwiLean.P5a.Renewal
