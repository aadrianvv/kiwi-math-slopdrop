import KiwiLean.R400.FourierTable10


#print axioms KiwiLean.R400.FourierCheck.averageBox_sound
#print axioms KiwiLean.R400.FourierCheck.winding_of_checkedFourierCase
#print axioms KiwiLean.R400.FourierCheck.table10_of_checkedFourierCase

open KiwiLean.R400.IntervalReplay
open KiwiLean.R400.FourierCheck

#eval show IO Unit from do
  match checkLengthBracket with
  | .ok true => pure ()
  | .ok false => throw (IO.userError "length bracket failed")
  | .error msg => throw (IO.userError msg)
  for t in [1:3] do
    match checkFourierCase t with
    | .error msg => throw (IO.userError s!"Fourier case {t}: {msg}")
    | .ok rows =>
      if rows.length != 21 then throw (IO.userError "wrong mode count")
      for i in [0:21] do
        let n : ℤ := (i : ℤ) - 10
        match rows[i]? with
        | none => throw (IO.userError "missing mode")
        | some z =>
          IO.println s!"fourier-dft:{t},{n},{z.re.lo},{z.re.hi},{z.im.lo},{z.im.hi}"
          if n ≠ 0 then IO.println s!"table-10:{t},{n},{table10Millionths t n}"
