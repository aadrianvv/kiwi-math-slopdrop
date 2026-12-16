module

public import KiwiLean.R400.FourierSampleD
public import KiwiLean.R400.FourierAlias24
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Rat.BigOperators

@[expose] public section

/-!
# R400 §5: the verified finite Fourier table calculation

The program follows `checks/general.py`:167–191 at Kiwi main
fbd11aa70792ef21f83c97d8dd8155b7314b6ed3. The 24 actual sample rectangles
are accumulated in order; the final division and both magnitude checks
use the original directed-rounding conventions.
-/

namespace KiwiLean.R400.FourierCheck

open IntervalReplay SampleD Finset

/-- With zero-based storage, the signed angles have indices -12 to 11. -/
def signedSample (j : ℕ) : ℤ := (j : ℤ) - 12

def collectRows (runner : ℕ → Except String Rectangle) : ℕ → ℕ → Except String (List Rectangle)
  | _, 0 => .ok []
  | j, n + 1 =>
    match runner j with
    | .error msg => .error msg
    | .ok first =>
      match collectRows runner (j + 1) n with
      | .error msg => .error msg
      | .ok rest => .ok (first :: rest)

def sampleBoxes (t : ℕ) (j n : ℕ) : Except String (List Rectangle) :=
  collectRows (fun i => sampleDBox t (signedSample i)) j n

/-- The original left fold. Abstracting its phase runner separates the
finite accumulation proof from the internals of the interval exponential. -/
def accumulateWith (phaseAt : ℕ → Except String Rectangle) :
    List Rectangle → ℕ → Rectangle → Except String Rectangle
  | [], _, acc => .ok acc
  | first :: rest, j, acc =>
    match phaseAt j with
    | .error msg => .error msg
    | .ok phase => accumulateWith phaseAt rest (j + 1) (acc.add (first.mul phase))

def accumulateDFT (mode : ℤ) (rows : List Rectangle) (j : ℕ) (acc : Rectangle) :
    Except String Rectangle :=
  accumulateWith (fun i => phaseBox mode (signedSample i)) rows j acc

def averageBox (rows : List Rectangle) (mode : ℤ) : Except String Rectangle :=
  match accumulateDFT mode rows 0 (Rectangle.real 0) with
  | .error msg => .error msg
  | .ok total => total.divide (Rectangle.real 24)

private def SelectedRows (runner : ℕ → Except String Rectangle) : ℕ → ℕ → List Rectangle → Prop
  | _, 0, [] => True
  | j, n + 1, first :: rest =>
    runner j = .ok first ∧ SelectedRows runner (j + 1) n rest
  | _, _, _ => False

private theorem collectRows_selected (runner : ℕ → Except String Rectangle) (j n : ℕ)
    {boxes : List Rectangle} (accepted : collectRows runner j n = .ok boxes) :
    SelectedRows runner j n boxes := by
  induction n generalizing j boxes with
  | zero =>
    have eq : ([] : List Rectangle) = boxes := Except.ok.inj accepted
    rw [← eq]
    trivial
  | succ n ih =>
    rw [collectRows] at accepted
    split at accepted
    next msg error => contradiction
    next first firstOk =>
      split at accepted
      next msg error => contradiction
      next rest restOk =>
        rw [← Except.ok.inj accepted]
        exact ⟨firstOk, ih (j + 1) restOk⟩

noncomputable section

def sourceSamples (t : ℕ) (ell : ℝ) (j : ℕ) : ℂ :=
  exactSampleD t ell (signedSample j)

private def exactPhase (mode : ℤ) (j : ℕ) : ℂ :=
  Complex.exp (-Complex.I * (mode : ℂ) * (angle (signedSample j) : ℂ))

private def exactSampleSum (sample phase : ℕ → ℂ) : ℕ → ℕ → ℂ
  | _, 0 => 0
  | j, n + 1 => sample j * phase j + exactSampleSum sample phase (j + 1) n

private theorem exactSampleSum_eq (sample phase : ℕ → ℂ) (j n : ℕ) :
    exactSampleSum sample phase j n = ∑ i ∈ Finset.range n, (sample (j + i) * phase (j + i)) := by
  induction n generalizing j with
  | zero => simp [exactSampleSum]
  | succ n ih =>
    rw [exactSampleSum, ih, Finset.sum_range_succ', Nat.add_zero, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => congrArg (fun k => sample k * phase k) (by omega)

private theorem phase_exact (mode : ℤ) (j : ℕ) :
    exactPhase mode j = samplePhase fourierRoot24 (-12) j (-mode) := by
  unfold exactPhase
  rw [fourierSamplePhase24_eq_exp]
  have angleEq : angle (signedSample j) = fourierSampleAngle24 j := by
    unfold angle signedSample fourierSampleAngle24
    push_cast
    ring
  rw [angleEq]
  congr 1
  push_cast
  ring

private theorem accumulateWith_sound (sampleAt phaseAt : ℕ → Except String Rectangle)
    (sample phase : ℕ → ℂ)
    (sampleSound : ∀ j box, sampleAt j = .ok box → box.Contains (sample j))
    (phaseSound : ∀ j box, phaseAt j = .ok box → box.Contains (phase j))
    (j n : ℕ) (boxes : List Rectangle) (selection : SelectedRows sampleAt j n boxes)
    {acc result : Rectangle} {a : ℂ} (accMem : acc.Contains a)
    (accepted : accumulateWith phaseAt boxes j acc = .ok result) :
    result.Contains (a + exactSampleSum sample phase j n) := by
  induction n generalizing j boxes acc result a with
  | zero =>
    cases boxes with
    | nil =>
      have eq : acc = result := Except.ok.inj accepted
      rw [← eq, exactSampleSum, add_zero]
      exact accMem
    | cons first rest => exact False.elim selection
  | succ n ih =>
    cases boxes with
    | nil => exact False.elim selection
    | cons first rest =>
      have selected : sampleAt j = .ok first ∧ SelectedRows sampleAt (j + 1) n rest := selection
      rw [accumulateWith] at accepted
      split at accepted
      next msg error => contradiction
      next p phaseOk =>
        have dataMem := sampleSound j first selected.1
        have phaseMem := phaseSound j p phaseOk
        have accNext : (acc.add (first.mul p)).Contains (a + sample j * phase j) :=
          Rectangle.add_sound accMem (Rectangle.mul_sound dataMem phaseMem)
        rw [exactSampleSum, ← add_assoc]
        exact ih (j + 1) rest selected.2 accNext accepted

/-- The box produced by the actual outward division encloses the exact
Fourier average, with no hypothesis on the box or its width. -/
theorem averageBox_sound (t : ℕ) {ell : ℝ}
    (ellNonneg : 0 ≤ ell) (ellValue : Real.cosh ell = 5)
    (lengthAccepted : checkLengthBracket = .ok true) (mode : ℤ)
    {rows : List Rectangle} (rowAccepted : sampleBoxes t 0 24 = .ok rows)
    {out : Rectangle} (accepted : averageBox rows mode = .ok out) :
    out.Contains (fourierAverage24 (sourceSamples t ell) mode) := by
  let sampleAt := fun j : ℕ => sampleDBox t (signedSample j)
  let phaseAt := fun j : ℕ => phaseBox mode (signedSample j)
  have smp (j : ℕ) (box : Rectangle) (ok : sampleAt j = .ok box) :
      box.Contains (sourceSamples t ell j) :=
    sampleDBox_sound t (signedSample j) ellNonneg ellValue lengthAccepted ok
  have phs (j : ℕ) (box : Rectangle) (ok : phaseAt j = .ok box) :
      box.Contains (exactPhase mode j) :=
    phaseBox_sound mode (signedSample j) ok
  have rowOk : collectRows sampleAt 0 24 = .ok rows := rowAccepted
  have selection : SelectedRows sampleAt 0 24 rows := collectRows_selected sampleAt 0 24 rowOk
  unfold averageBox at accepted
  split at accepted
  next msg error => contradiction
  next total totalOk =>
    have zero : (Rectangle.real 0).Contains 0 := by
      simpa only [Int.cast_zero, zero_div] using Rectangle.real_sound 0 1 (by decide)
    have totalWithOk : accumulateWith phaseAt rows 0 (Rectangle.real 0) = .ok total := totalOk
    have mem := accumulateWith_sound sampleAt phaseAt (sourceSamples t ell) (exactPhase mode)
      smp phs 0 24 rows selection zero totalWithOk
    rw [zero_add, exactSampleSum_eq] at mem
    have mem24 : (Rectangle.real 24).Contains 24 := by
      simpa only [Int.cast_ofNat, Int.cast_one, div_one] using Rectangle.real_sound 24 1 (by decide)
    unfold fourierAverage24 discreteCoefficient24
    simp only [Nat.zero_add, phase_exact] at mem
    exact Rectangle.divide_sound mem mem24 accepted

end
/-! ## Exact alias allowance and the published caps -/

/-- The source H table (10). The sign order is positive, then negative. -/
def table10Millionths (t : ℕ) (mode : ℤ) : ℕ :=
  let values :=
    if t = 1 then
      if mode < 0 then #[123000, 43000, 3000, 300, 100, 30, 10, 10, 10, 10]
      else #[752000, 163000, 11000, 2500, 200, 40, 10, 10, 10, 10]
    else
      if mode < 0 then #[28000, 15000, 4000, 300, 100, 30, 10, 10, 10, 10]
      else #[2189000, 267000, 34000, 4000, 500, 60, 10, 10, 10, 10]
  values.getD (mode.natAbs - 1) 0

def rectangleCap (box : Rectangle) : ℚ :=
  (box.magnitude : ℚ) / (scale : ℚ)

def aliasAllowance (mode : ℤ) : ℚ :=
  (6001 : ℚ) / (6 : ℚ) ^ (24 - mode.natAbs)

def modePasses (t : ℕ) (mode : ℤ) (out : Rectangle) : Bool :=
  if mode = 0 then
    decide (rectangleCap (out.add (Rectangle.real (t : ℤ))) + aliasAllowance mode < (1 / 10 : ℚ))
  else
    decide (rectangleCap out + aliasAllowance mode <
      (mode.natAbs : ℚ) * (table10Millionths t mode : ℚ) / 10 ^ 6)

def checkMode (t : ℕ) (rows : List Rectangle) (mode : ℤ) : Except String Rectangle :=
  match averageBox rows mode with
  | .error msg => .error msg
  | .ok out =>
    if modePasses t mode out then .ok out else .error "Fourier coefficient cap failed"

def modeTape (runner : ℤ → Except String Rectangle) : ℤ → ℕ → Except String (List Rectangle)
  | _, 0 => .ok []
  | start, count + 1 =>
    match runner start with
    | .error msg => .error msg
    | .ok first =>
      match modeTape runner (start + 1) count with
      | .error msg => .error msg
      | .ok rest => .ok (first :: rest)

/-- Check the actual 21 modes, with the distinct zero-mode winding test.
The 24 sample rectangles are evaluated once per case and reused. -/
def checkFourierCase (t : ℕ) : Except String (List Rectangle) :=
  if t = 1 ∨ t = 2 then
    match sampleBoxes t 0 24 with
    | .error msg => .error msg
    | .ok rows => modeTape (checkMode t rows) (-10) 21
  else .error "unknown Fourier case"

private theorem modeTape_hasAccepted (runner : ℤ → Except String Rectangle) (start : ℤ) (count : ℕ)
    {results : List Rectangle} (accepted : modeTape runner start count = .ok results)
    (i : ℕ) (within : i < count) : ∃ out, runner (start + (i : ℤ)) = .ok out := by
  induction count generalizing start results i with
  | zero => omega
  | succ count ih =>
    rw [modeTape] at accepted
    split at accepted
    next msg bad => contradiction
    next first firstOk =>
      split at accepted
      next msg bad => contradiction
      next rest restOk =>
        cases i with
        | zero => exact ⟨first, by simpa only [Nat.cast_zero, add_zero] using firstOk⟩
        | succ i =>
          have h : i < count := by omega
          have reindex : start + ((i + 1 : ℕ) : ℤ) = (start + 1) + (i : ℤ) := by
            push_cast
            ring
          rw [reindex]
          exact ih (start + 1) restOk i h

private theorem checkMode_passed (t : ℕ) (rows : List Rectangle) (mode : ℤ) {out : Rectangle}
    (accepted : checkMode t rows mode = .ok out) :
    averageBox rows mode = .ok out ∧ modePasses t mode out = true := by
  unfold checkMode at accepted
  split at accepted
  next msg bad => contradiction
  next candidate averageOk =>
    split at accepted
    next pass => rw [← Except.ok.inj accepted]; exact ⟨averageOk, pass⟩
    next fail => contradiction

private theorem case_hasPassedMode (t : ℕ) {results : List Rectangle}
    (accepted : checkFourierCase t = .ok results) (mode : ℤ) (band : mode.natAbs ≤ 10) :
    ∃ rows out, sampleBoxes t 0 24 = .ok rows ∧ averageBox rows mode = .ok out ∧
      modePasses t mode out = true := by
  unfold checkFourierCase at accepted
  split at accepted
  next known =>
    split at accepted
    next msg bad => contradiction
    next rows rowOk =>
      have mag : (mode.natAbs : ℤ) ≤ 10 := by exact_mod_cast band
      have other : -mode ≤ (mode.natAbs : ℤ) := by simpa only [Int.natAbs_neg] using
        (Int.le_natAbs (a := -mode))
      have lower : -10 ≤ mode := by omega
      have upper : mode ≤ 10 := Int.le_natAbs.trans mag
      let i := (mode + 10).toNat
      have within : i < 21 := by unfold i; omega
      have reindex : (-10 : ℤ) + (i : ℤ) = mode := by unfold i; omega
      obtain ⟨out, modeOk⟩ := modeTape_hasAccepted (checkMode t rows) (-10) 21 accepted i within
      rw [reindex] at modeOk
      exact ⟨rows, out, rowOk, checkMode_passed t rows mode modeOk⟩
  next unknown => contradiction

noncomputable section

private theorem rectangleCap_sound {box : Rectangle} {z : ℂ} (mem : box.Contains z) :
    ‖z‖ ≤ (rectangleCap box : ℝ) := by
  have scalePos : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
  simp only [rectangleCap, Rat.cast_div, Rat.cast_intCast]
  apply (le_div_iff₀ scalePos).2
  rw [mul_comm]
  exact Rectangle.magnitude_sound mem

private theorem aliasAllowance_cast (mode : ℤ) : (aliasAllowance mode : ℝ) = aliasError24 mode := by
  simp only [aliasAllowance, aliasError24, Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow]

private theorem realNat_sound (n : ℕ) : (Rectangle.real (n : ℤ)).Contains (n : ℂ) := by
  simpa only [Int.cast_natCast, Int.cast_one, div_one] using Rectangle.real_sound (n : ℤ) 1 (by decide)

private theorem passed_zeroMargin (t : ℕ) (box : Rectangle) (pass : modePasses t 0 box = true) :
    (rectangleCap (box.add (Rectangle.real (t : ℤ))) : ℝ) + aliasError24 0 < 1 / 10 := by
  have exactRat : rectangleCap (box.add (Rectangle.real (t : ℤ))) + aliasAllowance 0 < (1 / 10 : ℚ) :=
    of_decide_eq_true (by simpa [modePasses] using pass)
  have cast : ((rectangleCap (box.add (Rectangle.real (t : ℤ))) + aliasAllowance 0 : ℚ) : ℝ) <
      ((1 / 10 : ℚ) : ℝ) := by exact_mod_cast exactRat
  simpa only [Rat.cast_add, aliasAllowance_cast, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using cast

private theorem passed_logMargin (t : ℕ) (mode : ℤ) (nonzero : mode ≠ 0)
    (box : Rectangle) (pass : modePasses t mode box = true) :
    (rectangleCap box : ℝ) + aliasError24 mode <
      (mode.natAbs : ℝ) * (table10Millionths t mode : ℝ) / 10 ^ 6 := by
  have exactRat : rectangleCap box + aliasAllowance mode <
      (mode.natAbs : ℚ) * (table10Millionths t mode : ℚ) / 10 ^ 6 :=
    of_decide_eq_true (by simpa only [modePasses, ite_eq_right nonzero] using pass)
  have cast : ((rectangleCap box + aliasAllowance mode : ℚ) : ℝ) <
      (((mode.natAbs : ℚ) * (table10Millionths t mode : ℚ) / 10 ^ 6 : ℚ) : ℝ) := by
    exact_mod_cast exactRat
  simpa only [Rat.cast_add, aliasAllowance_cast, Rat.cast_div, Rat.cast_mul,
    Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat] using cast

/-- A successful original zero-mode check gives the integer winding -t,
conditional on the stated Fourier series, strip bound and integrality. -/
theorem winding_of_checkedFourierCase (t : ℕ) {ell : ℝ}
    (ellNonneg : 0 ≤ ell) (ellValue : Real.cosh ell = 5)
    (lengthAccepted : checkLengthBracket = .ok true)
    {results : List Rectangle} (accepted : checkFourierCase t = .ok results)
    (coefficient : ℤ → ℂ) (series : FourierSamples24 (sourceSamples t ell) coefficient)
    (strip : StripCoefficientBounds coefficient) (winding : ℤ)
    (integerMode : coefficient 0 = (winding : ℂ)) : winding = -(t : ℤ) := by
  obtain ⟨rows, box, rowsOk, boxOk, pass⟩ := case_hasPassedMode t accepted 0 (by decide)
  have bounds := averageBox_sound t ellNonneg ellValue lengthAccepted 0 rowsOk boxOk
  have shifted := Rectangle.add_sound bounds (realNat_sound t)
  exact winding_eq_of_zeroMode24 (sourceSamples t ell) coefficient series strip winding (t : ℤ) integerMode
    (rectangleCap (box.add (Rectangle.real (t : ℤ))) : ℝ)
    (by simpa only [Int.cast_natCast] using rectangleCap_sound shifted) (passed_zeroMargin t box pass)

/-- Exact source table (10), for every nonzero retained positive or negative
mode. Acceptance of the real complex-interval replay supplies the actual
numerical cap. The analytic sample representation, strip estimate (9) and
relation D_n=n h_n are explicit inputs. -/
theorem table10_of_checkedFourierCase (t : ℕ) {ell : ℝ}
    (ellNonneg : 0 ≤ ell) (ellValue : Real.cosh ell = 5)
    (lengthAccepted : checkLengthBracket = .ok true)
    {results : List Rectangle} (accepted : checkFourierCase t = .ok results)
    (coefficient logarithm : ℤ → ℂ) (series : FourierSamples24 (sourceSamples t ell) coefficient)
    (strip : StripCoefficientBounds coefficient)
    (relation : ∀ n : ℤ, n ≠ 0 → logarithm n = coefficient n / (n : ℂ))
    (mode : ℤ) (nonzero : mode ≠ 0) (band : mode.natAbs ≤ 10) :
    ‖logarithm mode‖ < (table10Millionths t mode : ℝ) / 10 ^ 6 := by
  obtain ⟨rows, box, rowsOk, boxOk, pass⟩ := case_hasPassedMode t accepted mode band
  have bounds := averageBox_sound t ellNonneg ellValue lengthAccepted mode rowsOk boxOk
  have absCast : |(mode : ℝ)| = (mode.natAbs : ℝ) := by
    simpa only [Int.cast_abs, Int.cast_natCast] using
      congrArg (fun n : ℤ => (n : ℝ)) (Int.abs_eq_natAbs mode)
  have normRelation : ‖logarithm mode‖ = ‖coefficient mode‖ / (mode.natAbs : ℝ) := by
    rw [relation mode nonzero, norm_div, Complex.norm_intCast, absCast]
  exact logarithmCoefficientCap24 (sourceSamples t ell) coefficient series strip mode band nonzero
    (logarithm mode) normRelation (rectangleCap box : ℝ) (table10Millionths t mode)
    (rectangleCap_sound bounds) (passed_logMargin t mode nonzero box pass)

end

end KiwiLean.R400.FourierCheck
