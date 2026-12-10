module

public import KiwiLean.Audit1_1Disk
public import KiwiLean.Audit1_1Bilateral

/-! The single analytic sampling identity used here is Poisson summation of
a translated, modulated compact radial power with its explicit disk transform.
The identity is independent of triangular numbers and of the q-series. -/

@[expose] public section
namespace KiwiLean.Audit1_1
open Real

noncomputable def mode1 (s a : ℤ) : ℂ :=
  Complex.exp (((2*π*s*((a:ℝ)+1/2)/8:ℝ):ℂ)*Complex.I)

noncomputable def spatialMode (s a : ℤ×ℤ) : ℂ := mode1 s.1 a.1 * mode1 s.2 a.2

noncomputable def modeRadius (s a : ℤ×ℤ) : ℝ :=
  √(((a.1:ℝ)-(s.1:ℝ)/8)^2+((a.2:ℝ)-(s.2:ℝ)/8)^2)

noncomputable def sampledFrequency (j n : ℕ) (s a : ℤ×ℤ) : ℂ :=
  ((-1:ℂ)^(a.1+a.2))*(diskTransform j n (modeRadius s a):ℂ)

/-- Sampling conventions are fixed on both sides. Avoiding the unshifted grid
lets the transform be evaluated everywhere at a positive radius. -/
def ShiftedDiskPoisson : Prop :=
  ∀ (j n : ℕ), 1 ≤ j → j ≤ 4 → 9500 ≤ n → ∀ s : ℤ×ℤ,
    s.1 % 8 ≠ 0 → s.2 % 8 ≠ 0 →
    HasSum (sampledFrequency j n s)
      (∑' a : ℤ×ℤ, spatialMode s a * (latticeDiskPower j n a : ℂ))

end KiwiLean.Audit1_1
