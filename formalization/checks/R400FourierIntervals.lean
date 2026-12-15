import KiwiLean.R400.FourierIntervalReplay


#print axioms KiwiLean.R400.IntervalReplay.RealBox.mul_sound
#print axioms KiwiLean.R400.IntervalReplay.Rectangle.divide_sound
#print axioms KiwiLean.R400.IntervalReplay.Rectangle.expBox_sound
#print axioms KiwiLean.R400.IntervalReplay.piBox_sound
#print axioms KiwiLean.R400.IntervalReplay.phaseBox_sound

#print axioms KiwiLean.R400.IntervalReplay.lengthBox_sound
#print axioms KiwiLean.R400.IntervalReplay.sampleExponentPair_sound
#print axioms KiwiLean.R400.IntervalReplay.sampleExponentPair_sound_of_cosh
#print axioms KiwiLean.R400.IntervalReplay.nomeShort_sound

open KiwiLean.R400.IntervalReplay

private def intervalTraceLine (b : Rectangle) : String :=
  s!"{b.re.lo},{b.re.hi},{b.im.lo},{b.im.hi}"

#eval show IO Unit from do
  match checkLengthBracket with
  | .ok true => pure ()
  | .ok false => throw (IO.userError "the two cosh comparisons failed")
  | .error msg => throw (IO.userError msg)
  for ni in [0:21] do
    let n : ℤ := (ni : ℤ) - 10
    for ji in [0:24] do
      let j : ℤ := (ji : ℤ) - 12
      match phaseBox n j with
      | .error msg => throw (IO.userError msg)
      | .ok w => IO.println s!"phase:{n},{j},{intervalTraceLine w}"
  for t in [1:3] do
    for ji in [0:24] do
      let j : ℤ := (ji : ℤ) - 12
      match sampleExponentPair t j with
      | .error msg => throw (IO.userError msg)
      | .ok (u, q) =>
        if !nomeShort q then throw (IO.userError "sample nome was not below 0.23")
        IO.println s!"sample:{t},{j},0,{intervalTraceLine u}"
        IO.println s!"sample:{t},{j},1,{intervalTraceLine q}"
