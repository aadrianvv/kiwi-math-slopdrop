import KiwiLean.R400.FourierSampleD


#print axioms KiwiLean.R400.SampleD.thetaCoefficient_small
#print axioms KiwiLean.R400.SampleD.degree42Error
#print axioms KiwiLean.R400.SampleD.thetaRatioBox_sound

#print axioms KiwiLean.R400.SampleD.derivativeBox_sound
#print axioms KiwiLean.R400.SampleD.logRateBox_sound
#print axioms KiwiLean.R400.SampleD.sampleDBox_sound

#print axioms KiwiLean.R400.SampleD.thetaCoefficient_first
#print axioms KiwiLean.R400.SampleD.thetaCoefficient_second
#print axioms KiwiLean.R400.SampleD.geometricThetaTail_lt
#print axioms KiwiLean.R400.SampleD.tauCurve_hasDerivAt
#print axioms KiwiLean.R400.SampleD.exactLogRate_eq_logDeriv_tauPrime
#print axioms KiwiLean.R400.SampleD.sample_logRate_eq_deriv

open KiwiLean.R400.IntervalReplay
open KiwiLean.R400.SampleD

#eval show IO Unit from do
  match checkLengthBracket with
  | .ok true => pure ()
  | .ok false => throw (IO.userError "length bracket failed")
  | .error msg => throw (IO.userError msg)
  for t in [1:3] do
    for ji in [0:24] do
      let j : ℤ := (ji : ℤ) - 12
      match sampleDBox t j with
      | .error msg => throw (IO.userError s!"sample {t},{j}: {msg}")
      | .ok z => IO.println s!"sample-d:{t},{j},{z.re.lo},{z.re.hi},{z.im.lo},{z.im.hi}"
