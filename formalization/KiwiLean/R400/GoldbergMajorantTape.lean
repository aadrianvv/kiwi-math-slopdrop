import KiwiLean.R400.CyclicMajorant

/-!
# R400: a pure-kernel cache interface for one actual majorant cell

A sequence of exact rounded cyclic products checks each cached power
once. The original harmonic formula and final charged row see those
already checked powers, rather than reducing the same recursive powers
inside every coefficient. This is proof factoring, not a change to the
executable arithmetic or an assertion that the generated numeric data
are trusted.
-/

set_option autoImplicit false

namespace KiwiLean.R400.MajorantTape

/-- A checked prefix of the actual cached powers, retaining its final row. -/
inductive PowerPrefix (base : PackedMajorantRow) (divisor : ℕ → ℕ) :
    ℕ → List PackedMajorantRow → PackedMajorantRow → Prop
  | zero : PowerPrefix base divisor 0 [packedIdentity] packedIdentity
  | snoc {k : ℕ} {rows : List PackedMajorantRow} {last next : PackedMajorantRow} :
      PowerPrefix base divisor k rows last →
      packedRoundedCyclicDiv (divisor (k + 1)) last base = next →
      PowerPrefix base divisor (k + 1) (rows ++ [next]) next

theorem powers_eq_of_prefix {base : PackedMajorantRow} {divisor : ℕ → ℕ}
    {k : ℕ} {rows : List PackedMajorantRow} {last : PackedMajorantRow}
    (checked : PowerPrefix base divisor k rows last) :
    packedPowersUpTo base divisor k = rows ∧ rows.getLastD packedIdentity = last := by
  induction checked with
  | zero => exact ⟨rfl, rfl⟩
  | snoc _ step ih =>
    constructor
    · rw [packedPowersUpTo, ih.1, ih.2, step]
    · simp

noncomputable def harmonicPairs (pPowers : List PackedMajorantRow) (t : ℕ) (lower upper : ℤ) :
    List (PackedMajorantRow × PackedMajorantRow) :=
  (List.range 10).map fun i =>
    (numericHarmonicRow pPowers t lower upper (i + 1) false,
      numericHarmonicRow pPowers t lower upper (i + 1) true)

noncomputable def combineMajorant (qPowers : List PackedMajorantRow)
    (harmonics : List (PackedMajorantRow × PackedMajorantRow)) (D₀ : PackedMajorantRow) :
    PackedMajorantRow :=
  let remainder := scaledCeil (logSeriesRemainder + outerSeriesRemainder)
  Vector.ofFn fun r => packedSlot D₀ r + logPowerSum qPowers r +
    (harmonics.map fun rows => packedSlot rows.1 r + packedSlot rows.2 r).sum + remainder

/-- Exact original assembly equation after the named powers and charge cache are checked. -/
theorem assemble_eq_of_caches (t : ℕ) (lower upper : ℤ) (P Q D₀ : PackedMajorantRow)
    {pPowers qPowers : List PackedMajorantRow} {lastP lastQ : PackedMajorantRow}
    (pCache : PowerPrefix P id 32 pPowers lastP)
    (qCache : PowerPrefix Q (fun _ => 1) 32 qPowers lastQ)
    {harmonics : List (PackedMajorantRow × PackedMajorantRow)}
    (charges : harmonicPairs pPowers t lower upper = harmonics) {result : PackedMajorantRow}
    (combine : combineMajorant qPowers harmonics D₀ = result) :
    assembleMajorantRow t lower upper P Q D₀ = result := by
  unfold assembleMajorantRow
  rw [(powers_eq_of_prefix pCache).1, (powers_eq_of_prefix qCache).1]
  change combineMajorant qPowers (harmonicPairs pPowers t lower upper) D₀ = result
  rwa [charges]

theorem guardedMajorantRow_eq_of_accepted {t k : ℕ} {lower upper : ℤ} {P Q D₀ : PackedMajorantRow}
    (guard : (guardedMajorantRow t k lower upper P Q D₀).isOk = true) :
    guardedMajorantRow t k lower upper P Q D₀ = .ok (assembleMajorantRow t lower upper P Q D₀) := by
  generalize run : guardedMajorantRow t k lower upper P Q D₀ = computed at guard ⊢
  cases computed with
  | error msg => contradiction
  | ok value =>
    unfold guardedMajorantRow at run
    split_ifs at run
    exact run.symm

theorem replayMajorantCell_eq_of_cache (t k : ℕ) {P Q D₀ out : PackedMajorantRow}
    (initial : initialMajorantRows t (shiftLower k) (shiftUpper k) = (P, Q, D₀))
    (guard : (guardedMajorantRow t k (shiftLower k) (shiftUpper k) P Q D₀).isOk = true)
    (assembled : assembleMajorantRow t (shiftLower k) (shiftUpper k) P Q D₀ = out)
    {result : ℚ × ℚ} (readouts : majorantReadout out = result) :
    replayMajorantCell t k = .ok result := by
  have row : replayMajorantCellRow t k = .ok out := by
    change (match initialMajorantRows t (shiftLower k) (shiftUpper k) with
      | (p, q, d) => guardedMajorantRow t k (shiftLower k) (shiftUpper k) p q d) = .ok out
    rw [initial]
    change guardedMajorantRow t k (shiftLower k) (shiftUpper k) P Q D₀ = .ok out
    rw [guardedMajorantRow_eq_of_accepted guard, assembled]
  change (replayMajorantCellRow t k >>= fun result => pure (majorantReadout result)) = .ok result
  rw [row]
  exact congrArg Except.ok readouts

end KiwiLean.R400.MajorantTape
