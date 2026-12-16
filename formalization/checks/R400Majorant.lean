
#print axioms KiwiLean.R400.fold_charge11
#print axioms KiwiLean.R400.numericHarmonicWeight_dom
#print axioms KiwiLean.R400.assembleMajorantRow_dom
#print axioms KiwiLean.R400.cyclicMass_le_of_packed
#print axioms KiwiLean.R400.logSeriesRemainder_dom
#print axioms KiwiLean.R400.expPowerRemainder_dom
#print axioms KiwiLean.R400.outerSeriesRemainder_dom
#print axioms KiwiLean.R400.initialMajorantRows_dom
#print axioms KiwiLean.R400.majorantReadout_sound
#print axioms KiwiLean.R400.replayMajorantCellRow_dom
#print axioms KiwiLean.R400.replayMajorantCell_sound

#eval show IO Unit from do
  let expected := Except.ok ((190505, 9185), (528280, 16199))
  match KiwiLean.R400.majorantReplay with
  | .error msg => throw (IO.userError msg)
  | .ok result =>
    if (Except.ok result : Except String ((ℕ × ℕ) × (ℕ × ℕ))) = expected then
      IO.println s!"R400 §6 replay matched: {result}"
    else
      throw (IO.userError s!"R400 §6 replay mismatch: {result}")
