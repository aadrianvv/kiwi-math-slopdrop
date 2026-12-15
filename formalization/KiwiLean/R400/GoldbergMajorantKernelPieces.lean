import KiwiLean.R400.GoldbergPackedPowerTape
import KiwiLean.R400.GoldbergMajorantNumericTape

/- Exact original majorant-cell assembly, without the independent Fourier pieces. -/
set_option autoImplicit false

namespace KiwiLean.R400.GoldbergKernelPieces

open GoldbergPackedConvolution GoldbergPackedPowerBounds GoldbergPackedPowerTape
open MajorantTape NumericTape

/-- Executable candidate cache values, with every step justified by a
kernel-checked equality for the fast equivalent radix evaluator. -/
inductive RadixPowerPrefix (base : PackedMajorantRow) (divisor : ℕ → ℕ) :
    ℕ → List PackedMajorantRow → PackedMajorantRow → Prop
  | zero : RadixPowerPrefix base divisor 0 [packedIdentity] packedIdentity
  | snoc {k : ℕ} {rows : List PackedMajorantRow} {last next : PackedMajorantRow} :
      RadixPowerPrefix base divisor k rows last →
      packedCyclicDivViaRadix (divisor (k + 1)) last base = next →
      RadixPowerPrefix base divisor (k + 1) (rows ++ [next]) next

theorem RadixPowerPrefix.toOriginal {base : PackedMajorantRow} {divisor : ℕ → ℕ}
    {k : ℕ} {rows : List PackedMajorantRow} {last : PackedMajorantRow}
    (checked : RadixPowerPrefix base divisor k rows last)
    (baseMass : rowMass base ≤ majorantScale) (positive : ∀ i, 0 < divisor (i + 1)) :
    PowerPrefix base divisor k rows last := by
  induction checked with
  | zero => exact .zero
  | snoc _ step earlier =>
    exact GoldbergPackedPowerTape.PowerPrefix.snoc_radix baseMass positive earlier step

/-- Only the third initialized row depends on the value orientation. -/
theorem initialBaseRows_case_independent (t other : ℕ) (low high : ℤ) :
    ((initialMajorantRows t low high).1, (initialMajorantRows t low high).2.1) =
      ((initialMajorantRows other low high).1, (initialMajorantRows other low high).2.1) := rfl

/-- The common cache piece is independent of the trace-ten value choice:
both initial P and Q are functions only of the shift interval. -/
structure SharedRadixPowers (P Q : PackedMajorantRow) (pPowers qPowers : List PackedMajorantRow) : Prop where
  p : ∃ last, RadixPowerPrefix P id 32 pPowers last
  q : ∃ last, RadixPowerPrefix Q (fun _ => 1) 32 qPowers last

/-- Join the reusable radix-power cache and the actual case-specific data.
The result is an equation for the literal original step, not for a
replacement checker or a new acceptance predicate. -/
theorem replayMajorantCell_eq_of_checked_pieces (t k : ℕ)
    {P Q D₀ out : PackedMajorantRow} {pPowers qPowers : List PackedMajorantRow}
    {harmonics : List (PackedMajorantRow × PackedMajorantRow)} {readout : ℚ × ℚ}
    (shared : SharedRadixPowers P Q pPowers qPowers)
    (initial : initialMajorantRows t (shiftLower k) (shiftUpper k) = (P, Q, D₀))
    (guard : (guardedMajorantRow t k (shiftLower k) (shiftUpper k) P Q D₀).isOk = true)
    (charges : harmonicPairs pPowers t (shiftLower k) (shiftUpper k) = harmonics)
    (assemble : combineMajorant qPowers harmonics D₀ = out)
    (terminal : majorantReadout out = readout) :
    replayMajorantCell t k = .ok readout := by
  obtain ⟨massP, massQ⟩ := acceptedGuard_base_masses guard
  obtain ⟨_, pChecked⟩ := shared.p
  obtain ⟨_, qChecked⟩ := shared.q
  apply replayMajorantCell_eq_of_cache t k initial guard _ terminal
  exact assemble_eq_of_caches t (shiftLower k) (shiftUpper k) P Q D₀
    (pChecked.toOriginal massP (fun i => Nat.succ_pos i))
    (qChecked.toOriginal massQ (by intro i; decide))
    charges assemble

end KiwiLean.R400.GoldbergKernelPieces
