import KiwiLean.R400.FourierTable10

/-! The exact Fourier-side declarations of the earlier shared numeric tape. -/

set_option autoImplicit false

namespace KiwiLean.R400.NumericTape

open IntervalReplay FourierCheck

/-- An accepted consecutive tape, with the exact input and result at every position. -/
inductive AcceptedTape {α β : Type} (step : α → α) (run : α → Except String β) :
    α → List β → Prop
  | nil (start : α) : AcceptedTape step run start []
  | cons {start : α} {first : β} {rest : List β} :
      run start = .ok first → AcceptedTape step run (step start) rest →
      AcceptedTape step run start (first :: rest)

/-- The actual sample collector follows an accepted tape of its own runner. -/
theorem collectRows_eq_of_tape (runner : ℕ → Except String Rectangle) {j : ℕ} {rows : List Rectangle}
    (tape : AcceptedTape (· + 1) runner j rows) :
    collectRows runner j rows.length = .ok rows := by
  induction tape with
  | nil => rfl
  | cons head _ ih => simp only [List.length_cons, collectRows, head, ih]

/-- The actual consecutive Fourier mode check follows its accepted tape. -/
theorem modeTape_eq_of_tape (runner : ℤ → Except String Rectangle) {j : ℤ} {rows : List Rectangle}
    (tape : AcceptedTape (· + 1) runner j rows) :
    modeTape runner j rows.length = .ok rows := by
  induction tape with
  | nil => rfl
  | cons head _ ih => simp only [List.length_cons, modeTape, head, ih]

/-- Closing exactly one Fourier case, including its original sample and mode guards. -/
theorem checkFourierCase_eq_of_tapes {t : ℕ} (valid : t = 1 ∨ t = 2)
    {samples modes : List Rectangle} (sampleSize : samples.length = 24)
    (modeSize : modes.length = 21)
    (sampleTape : AcceptedTape (· + 1) (fun j => SampleD.sampleDBox t (signedSample j)) 0 samples)
    (checkTape : AcceptedTape (· + 1) (checkMode t samples) (-10) modes) :
    checkFourierCase t = .ok modes := by
  have readSamples := collectRows_eq_of_tape _ sampleTape
  have readModes := modeTape_eq_of_tape _ checkTape
  rw [sampleSize] at readSamples
  rw [modeSize] at readModes
  unfold checkFourierCase sampleBoxes
  simpa only [valid, ↓reduceIte, readSamples] using readModes

/-- Left fold of the exact pairing operation used by the original DFT. -/
def foldPair (acc : Rectangle) (pair : Rectangle × Rectangle) : Rectangle :=
  acc.add (pair.1.mul pair.2)

theorem accumulateWith_eq_of_phaseTape (runner : ℕ → Except String Rectangle)
    {j : ℕ} {phases : List Rectangle} (tape : AcceptedTape (· + 1) runner j phases)
    (samples : List Rectangle) (size : phases.length = samples.length) (acc : Rectangle) :
    accumulateWith runner samples j acc = .ok ((samples.zip phases).foldl foldPair acc) := by
  induction tape generalizing samples acc with
  | nil =>
    cases samples <;> simp_all [accumulateWith]
  | cons head _ ih =>
    cases samples with
    | nil => simp at size
    | cons sample rest =>
      have tailSize := Nat.succ.inj size
      simpa [accumulateWith, head, foldPair] using ih rest tailSize (acc.add (sample.mul _))

/-- One Fourier mode is checked using the true rounded phase table and one
small folded calculation. The exact sample order, rounding and winding test
are still those of the original checker. -/
theorem checkMode_eq_of_phaseTape (t : ℕ) (mode : ℤ) {samples phases : List Rectangle}
    (tape : AcceptedTape (· + 1) (fun j => phaseBox mode (signedSample j)) 0 phases)
    (size : phases.length = samples.length) {out : Rectangle}
    (outward : ((samples.zip phases).foldl foldPair (Rectangle.real 0)).divide (Rectangle.real 24) = .ok out)
    (passes : modePasses t mode out = true) :
    checkMode t samples mode = .ok out := by
  have folded := accumulateWith_eq_of_phaseTape _ tape samples size (Rectangle.real 0)
  change accumulateDFT mode samples 0 (Rectangle.real 0) = _ at folded
  simp [checkMode, averageBox, folded, outward, passes]

end KiwiLean.R400.NumericTape
