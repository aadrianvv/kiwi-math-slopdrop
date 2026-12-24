import KiwiLean.R400.FourierIntervalReplay

set_option autoImplicit false
set_option Elab.async false

namespace KiwiLean.R400.GoldbergFourierCertificates

open IntervalReplay

set_option maxRecDepth 12000 in
theorem originalLengthBracket : checkLengthBracket = .ok true := by decide +kernel

end KiwiLean.R400.GoldbergFourierCertificates

#print axioms KiwiLean.R400.GoldbergFourierCertificates.originalLengthBracket
