import KiwiLean.R400.GoldbergGeneratedFourierCase1
import KiwiLean.R400.GoldbergGeneratedFourierCase2

set_option autoImplicit false
set_option Elab.async false

namespace KiwiLean.R400.GoldbergFourierCertificates

open FourierCheck

theorem accepted (t : ℕ) (valid : t = 1 ∨ t = 2) :
    ∃ boxes, checkFourierCase t = .ok boxes := by
  rcases valid with rfl | rfl
  · exact ⟨_, Generated.FourierCase1.exactOriginalFourierCase⟩
  · exact ⟨_, Generated.FourierCase2.exactOriginalFourierCase⟩

end KiwiLean.R400.GoldbergFourierCertificates

#print axioms KiwiLean.R400.GoldbergFourierCertificates.accepted
