import KiwiLean.R400.GoldbergConnectedTraceTen
import Init.Data.Range.Lemmas

/-!
# R400: lift small closed arithmetic facts to the exact original checkers

The interval and cyclic-majorant programs remain unchanged. A finite
witness tape allows each arithmetic equality to be checked separately,
then supplies precisely the existing `checkFourierCase` and
`certifyMajorantCase` propositions. None of the tape entries are an
axiom: the intended consumers prove their closed equations in the kernel.
-/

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

private def firstTarget (t : ℕ) : ℚ := if t = 1 then 21 / 100 else 54 / 100

/-- A single actual cell replay and its two strict rational terminal bounds. -/
def CellAccepted (t k : ℕ) : Prop :=
  ∃ result : ℚ × ℚ, replayMajorantCell t k = .ok result ∧
    result.1 < firstTarget t ∧ result.2 < 25 / 1000

theorem cellAccepted_of_exact {t k : ℕ} {result : ℚ × ℚ}
    (exactReadout : replayMajorantCell t k = .ok result)
    (strict : result.1 < (if t = 1 then (21 : ℚ) / 100 else 54 / 100) ∧ result.2 < 25 / 1000) :
    CellAccepted t k :=
  ⟨result, exactReadout, strict.1, strict.2⟩

private def cellStep (t k : ℕ) (acc : ℚ × ℚ) : Except String (ForInStep (ℚ × ℚ)) := do
  let (a, b) ← replayMajorantCell t k
  pure (.yield (max acc.1 a, max acc.2 b))

private def cellFinish (t : ℕ) (state : ℚ × ℚ) : Except String (ℕ × ℕ) := do
  if ¬(state.1 < firstTarget t ∧ state.2 < 25 / 1000) then throw "terminal cap failed"
  return (((10 ^ 6 : ℚ) * state.1).ceil.toNat, ((10 ^ 6 : ℚ) * state.2).ceil.toNat)

private theorem certifyMajorantCase_eq_fold (t : ℕ) :
    certifyMajorantCase t =
      (forIn (List.range 65) ((0 : ℚ), (0 : ℚ)) (cellStep t) >>= cellFinish t) := by
  change (forIn ([:65] : Std.Legacy.Range) ((0 : ℚ), (0 : ℚ)) (cellStep t) >>= cellFinish t) =
    (forIn (List.range 65) (0, 0) (cellStep t) >>= cellFinish t)
  rw [Std.Legacy.Range.forIn_eq_forIn_range', List.range_eq_range']
  rfl

private theorem cellFold_accepted (t : ℕ) (cells : List ℕ) (acc : ℚ × ℚ)
    (admissible : ∀ k ∈ cells, CellAccepted t k)
    (accFirst : acc.1 < firstTarget t) (accTail : acc.2 < 25 / 1000) :
    ∃ state, forIn cells acc (cellStep t) = .ok state ∧
      state.1 < firstTarget t ∧ state.2 < 25 / 1000 := by
  induction cells generalizing acc with
  | nil =>
    exact ⟨acc, rfl, accFirst, accTail⟩
  | cons k rest ih =>
    obtain ⟨⟨a,b⟩, h, ha, hb⟩ := admissible k List.mem_cons_self
    have others : ∀ m ∈ rest, CellAccepted t m :=
      fun m hm => admissible m (List.mem_cons_of_mem _ hm)
    obtain ⟨state, stateRun, stateFirst, stateTail⟩ :=
      ih (max acc.1 a, max acc.2 b) others (max_lt accFirst ha) (max_lt accTail hb)
    refine ⟨state, ?_, stateFirst, stateTail⟩
    rw [List.forIn_cons]
    unfold cellStep
    rw [h]
    exact stateRun

/-- Closing a case from exactly the 65 actual replay cells and their strict bounds. -/
theorem certifyMajorantCase_accepted_of_cells (t : ℕ) (cells : ∀ k : Fin 65, CellAccepted t k) :
    ∃ result, certifyMajorantCase t = .ok result := by
  have capPos : 0 < firstTarget t := by
    unfold firstTarget
    split <;> norm_num
  obtain ⟨state, run, first, tail⟩ := cellFold_accepted t (List.range 65) (0, 0)
    (fun k h => cells ⟨k, List.mem_range.mp h⟩) capPos (by norm_num)
  rw [certifyMajorantCase_eq_fold, run]
  change ∃ result, cellFinish t state = .ok result
  refine ⟨(((10 ^ 6 : ℚ) * state.1).ceil.toNat, ((10 ^ 6 : ℚ) * state.2).ceil.toNat), ?_⟩
  simp [cellFinish, first, tail]
  rfl

end KiwiLean.R400.NumericTape
