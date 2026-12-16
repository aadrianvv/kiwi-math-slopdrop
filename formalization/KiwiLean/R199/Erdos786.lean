import KiwiLean.R199.CrossingCoarse
import KiwiLean.R199.CrossingFine
import KiwiLean.R199.CrossingTerminal
import KiwiLean.R199.GapReduction

/-!
# Erdős 786: the finite equal-product extremum and stability

The Fourier/dyadic reduction and the necessary sign-spectrum estimates are
both proved here. The proof of the latter uses the crossing and running
average method of Granville and Soundararajan, *The spectrum of
multiplicative functions*, §5, in a direct finite arithmetic form.

The products are over subsets (no repeated use of an element within one
product). The parity version is the weaker restriction on admissible sets.
This is a finite asymptotic result; no single infinite set is asserted.
-/

namespace KiwiLean.R199

open Finset Filter
open scoped symmDiff Topology

theorem Crossing.terminal : Crossing.Terminal :=
  Crossing.terminal_of_estimates Crossing.Sample.coarse Crossing.Sample.fine Crossing.Sample.part

theorem early_gap : EarlyGap := Crossing.terminal.early

theorem large_real_mean : LargeRealMean := Crossing.terminal.positive

theorem sign_endpoint : GSEndpoint := early_gap.endpoint

/-- Sharp common density, Hall–Montgomery example and symmetric-difference
stability for all near-extremal equal-parity families. -/
theorem erdos786 :
    (∀ N : ℕ, extremizer N ⊆ segment N ∧ EqualLength (extremizer N)) ∧
    (∀ N : ℕ, (extremizer N).card ≤ M N ∧ M N ≤ M₂ N ∧ M₂ N ≤ N) ∧
    Tendsto (fun N => ((extremizer N).card : ℝ)/N) atTop (𝓝 alpha) ∧
    Tendsto (fun N => (M N : ℝ)/N) atTop (𝓝 alpha) ∧
    Tendsto (fun N => (M₂ N : ℝ)/N) atTop (𝓝 alpha) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ A ⊆ segment N, EqualParity A → (alpha-δ)*N ≤ A.card →
        ((A ∆ extremizer N).card:ℝ) ≤ ε*N :=
  ⟨fun N => ⟨extremizer_subset N,extremizer_equalLength N⟩,
    erdos786_of_gaps early_gap large_real_mean⟩

end KiwiLean.R199
