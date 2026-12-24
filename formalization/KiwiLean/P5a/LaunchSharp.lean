import KiwiLean.P5a.LaunchAdapt
import KiwiLean.P5a.LaunchScheme
import KiwiLean.P5a.SpreadUpper

/-! The only input here is a property of the finite fair sign words.
The proposal law, angular estimates, launch safety, observational
alignment, and random horizon are constructed rather than assumed. -/
namespace KiwiLean.P5a.Renewal
open MeasureTheory Filter Real Crossing Crossing.Dual.Launch

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ℕ → Ω → ℝ}

theorem spread_out_order_of_rows (h : Replay.HasRows) (hx : CenteredWalk X μ)
    (hs : ∃ k : ℕ, 0 < k ∧ HasACPart (μ.map (fun ω => walk (sample X ω) k))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * √n * (log n)^(3/4:ℝ) ≤ meanLis X μ n ∧
      meanLis X μ n ≤ C * √n * (log n)^(3/4:ℝ) := by
  obtain ⟨c,hc,hl⟩ := spread_out_lower_of_crossings hx hs
    (bounded_schemes (rows_of_records h))
  obtain ⟨C,hC,hu⟩ := spread_out_upper hx hs
  refine ⟨c,C,hc,hC,?_⟩
  filter_upwards [hl,hu] with n hn hm
  exact ⟨(mul_assoc _ _ _).le.trans hn,hm⟩

#print axioms spread_out_order_of_rows
end KiwiLean.P5a.Renewal
