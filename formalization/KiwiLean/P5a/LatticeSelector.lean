import KiwiLean.P5a.LatticeSharp
import KiwiLean.P5a.RecordSelector

/-! The sharp lattice rate, with the deterministic row contract discharged. -/
namespace KiwiLean.P5a
open AddSubgroup MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {d : ℝ}

theorem CenteredWalk.lattice_sharp (hx : CenteredWalk X μ)
    (hd : 0 < d) (hl : ∀ᵐ ω ∂μ, X 0 ω ∈ zmultiples d) :
    PowerRates X μ (3/2) :=
  hx.lattice_sharp_of_rows hd hl Replay.selector

#print axioms CenteredWalk.lattice_sharp
end KiwiLean.P5a
