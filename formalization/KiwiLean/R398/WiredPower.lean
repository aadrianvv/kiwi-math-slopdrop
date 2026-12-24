import KiwiLean.R398.DiskNormalize
import KiwiLean.R398.WiredComparison

/-!
# Quantitative inputs before the cancellation in §8

These are estimates on the actual wired exploration, not a site
probability ratio or an absolute normalization. Shrinking the target
power permits a loss of one power in the rough annular bound and
leaves two powers in the circuit-coupling error.
-/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Set Real
noncomputable section

def meso (γ R : ℝ) : ℝ := R ^ (1-γ)

def testMass (h : ℝ → ℝ) (U : Set Site) (ℓ : ℝ) : ℝ :=
  radius U ^ armExponent * smooth h ℓ U

/-- Two-domain estimates on a shared test scale. The rough bounds are
only needed on the second domain. -/
structure WiredAt (h : ℝ → ℝ) (k K ℓ x : ℝ) (U V : Set Site) : Prop where
  large : 1 ≤ ℓ
  inner_left : inner ℓ ⊆ U
  inner_right : inner ℓ ⊆ V
  coupling : ∃ pair : CircuitPair U V ℓ, pair.error ≤ K * x^2
  test_left : |testMass h U ℓ / (k * ℓ ^ armExponent) - 1| ≤ K * x
  test_right : |testMass h V ℓ / (k * ℓ ^ armExponent) - 1| ≤ K * x
  attach : diskProb (50*ℓ) ≤ K * condArm V ℓ
  rough : radius V ^ armExponent * reachProb V ℓ * x ≤ K * ℓ ^ armExponent

def WiredPower (η : ℝ) : Prop :=
  ∃ (h : ℝ → ℝ) (k γ K R₀ : ℝ), Window h ∧ 0 < k ∧ 0 < γ ∧ γ < 1 ∧ 1 ≤ K ∧
    ∀ U V : Set Site, Domain U → Domain V → R₀ ≤ radius U →
      radius U / 3 ≤ radius V → radius V ≤ 3 * radius U →
        WiredAt h k K (meso γ (radius U)) (radius U ^ (-η)) U V

end
end KiwiLean.R398.Arm
