import KiwiLean.R400.FourierSampleD

/-! A reflection check compares the three exact stored theta rectangles.
The actual recurrence is not changed. -/
set_option autoImplicit false
set_option Elab.async false

namespace KiwiLean.R400.FourierSampleTape

open SampleD

theorem thetaPartialBoxes_eq {a b : ThetaPartialBox}
    (matched : a.numerator = b.numerator ∧ a.denominator = b.denominator ∧ a.power = b.power) :
    a = b := by
  rcases matched with ⟨num, den, pow⟩
  cases a
  cases b
  cases num
  cases den
  cases pow
  rfl

end KiwiLean.R400.FourierSampleTape
