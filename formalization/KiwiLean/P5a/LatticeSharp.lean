import KiwiLean.P5a.LatticeLower
import KiwiLean.P5a.FineSharp
import KiwiLean.P5a.PowerRates

/-! # Sharp weak-LIS rates on lattices through zero

The increment law may have atoms at zero and unbounded support.
No alignment of the lattice span with the skeleton radius is assumed. -/
namespace KiwiLean.P5a
open AddSubgroup MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : ℕ → Ω → ℝ} {d : ℝ}

theorem CenteredWalk.lattice_sharp_of_rows (hx : CenteredWalk X μ)
    (hd : 0 < d) (hl : ∀ᵐ ω ∂μ, X 0 ω ∈ zmultiples d) (rows : Replay.HasRows) :
    PowerRates X μ (3/2) := by
  obtain ⟨c,hc,h₁⟩ := Crossing.Dual.LatticeHit.lattice_lower rows hx hd hl
  obtain ⟨C,hC,h₂⟩ := hx.sharp_upper
  refine hx.toIID.tails_of_power_order ⟨c,C,hc,hC,?_⟩
  simpa only [target,mul_assoc] using h₁.and h₂

#print axioms CenteredWalk.lattice_sharp_of_rows
end KiwiLean.P5a
