import KiwiLean.R400.GoldbergMajorantEnvelopeTransfer
import KiwiLean.R400.GoldbergGeneratedEnvelopeA
import KiwiLean.R400.GoldbergGeneratedEnvelopeB
import KiwiLean.R400.GoldbergGeneratedEnvelopeC
import KiwiLean.R400.GoldbergGeneratedEnvelopeD
import KiwiLean.R400.GoldbergGeneratedCell1_64

/-!
# Kernel certificate of both original Goldberg majorant acceptances

The old shift-cell guards and evaluator remain unchanged. Four widened
comparison windows and one independently checked original cell supply
the exact 130 original cell acceptances via inequalities, rather than
computing those 130 readouts individually. The original fold is retained.
-/
set_option autoImplicit false
set_option Elab.async false

namespace KiwiLean.R400.GoldbergMajorantCertificates

open MajorantEnvelope

theorem caseOne : ∃ output, certifyMajorantCase 1 = .ok output :=
  caseOneAccepted_of_window_and_finalCell Generated.EnvelopeD.windowStrict
    Generated.Cell1_64.originalCellAccepted

theorem caseTwo : ∃ output, certifyMajorantCase 2 = .ok output :=
  caseAccepted_of_three_windows 2 (Or.inr rfl) Generated.EnvelopeA.windowStrict
    Generated.EnvelopeB.windowStrict Generated.EnvelopeC.windowStrict

theorem accepted (t : ℕ) (both : t = 1 ∨ t = 2) :
    ∃ output, certifyMajorantCase t = .ok output := by
  rcases both with rfl | rfl
  · exact caseOne
  · exact caseTwo

theorem exactOriginalMajorantAccepted : ∃ output, majorantReplay = .ok output :=
  majorantReplay_accepted_of_cases caseOne caseTwo

end KiwiLean.R400.GoldbergMajorantCertificates

#print axioms KiwiLean.R400.GoldbergMajorantCertificates.caseOne
#print axioms KiwiLean.R400.GoldbergMajorantCertificates.caseTwo
#print axioms KiwiLean.R400.GoldbergMajorantCertificates.accepted
#print axioms KiwiLean.R400.GoldbergMajorantCertificates.exactOriginalMajorantAccepted
