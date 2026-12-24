import KiwiLean.R400.FourierSampleD

/-!
# R400: check an actual Fourier sample without expanding its theta recursion

An explicit nome and checked small theta steps recover the exact 43-term
sample calculation. The analytic sample code, its nome size guard and
its final rectangular combination are not replaced by a data oracle.
-/

set_option autoImplicit false

namespace KiwiLean.R400.FourierSampleTape

open IntervalReplay SampleD

/-- The three exact rectangular updates of the original theta accumulator. -/
def thetaStep (t n : ℕ) (q : Rectangle) (s : ThetaPartialBox) : ThetaPartialBox :=
  let c := thetaCoefficientTable t n
  ⟨s.numerator.add ((Rectangle.real (n * c : ℕ)).mul s.power),
    s.denominator.add ((Rectangle.real (c : ℤ)).mul s.power),
    s.power.mul q⟩

/-- Exact named checkpoints for the original theta partial sums and nome powers. -/
inductive ThetaTrace (t : ℕ) (q : Rectangle) : ℕ → ThetaPartialBox → Prop
  | zero : ThetaTrace t q 0 ⟨Rectangle.real 0, Rectangle.real 0, Rectangle.real 1⟩
  | snoc {n : ℕ} {old next : ThetaPartialBox} :
      ThetaTrace t q n old → thetaStep t n q old = next → ThetaTrace t q (n + 1) next

theorem thetaPartialBox_eq_of_trace {t n : ℕ} {q : Rectangle} {result : ThetaPartialBox}
    (trace : ThetaTrace t q n result) : thetaPartialBox t q n = result := by
  induction trace with
  | zero => rfl
  | snoc _ step ih =>
    change thetaStep t _ q (thetaPartialBox t q _) = _
    rwa [ih]

/-- The exact geometric data consumed by the original `sampleDBox`. -/
theorem geometryBoxes_eq_of_parts {t : ℕ} {j : ℤ}
    {alpha u tau derivative rate nome : Rectangle}
    (alphaOk : alphaBox t = .ok alpha) (uOk : sampleU t j = .ok u)
    (tauOk : sampleTau u = .ok tau) (derivativeOk : derivativeBox alpha u = .ok derivative)
    (rateOk : logRateBox alpha u = .ok rate) (nomeOk : sampleNome tau = .ok nome) :
    geometryBoxes t j = .ok ⟨derivative, rate, nome⟩ := by
  unfold geometryBoxes
  rw [alphaOk, uOk]
  dsimp only
  rw [tauOk]
  dsimp only
  rw [derivativeOk]
  dsimp only
  rw [rateOk]
  dsimp only
  rw [nomeOk]

/-- The literal quotient stage after checking the original power accumulator. -/
theorem thetaRatioBox_eq_of_trace {t : ℕ} {q : Rectangle} {sums : ThetaPartialBox}
    (thetaTrace : ThetaTrace t q 43 sums) {theta : Rectangle}
    (ratio : thetaRatioStage t sums = .ok theta) : thetaRatioBox t q = .ok theta :=
  (congrArg (thetaRatioStage t) (thetaPartialBox_eq_of_trace thetaTrace)).trans ratio

private theorem sampleDBox_eq_of_quotient {t : ℕ} {j : ℤ} {geo : GeometryBoxes}
    (geometryOk : geometryBoxes t j = .ok geo) (nomeTest : nomeShort geo.nome = true)
    {theta out : Rectangle} (ratio : thetaRatioBox t geo.nome = .ok theta)
    (combine : combineDBox geo.derivative geo.rate theta = out) :
    sampleDBox t j = .ok out := by
  unfold sampleDBox
  rw [geometryOk]
  change ((if nomeShort geo.nome then
    match thetaRatioBox t geo.nome with
    | .error msg => .error msg
    | .ok att => .ok (combineDBox geo.derivative geo.rate att)
    else .error "sample nome is not below 0.23") : Except String Rectangle) = _
  rw [ite_eq_left nomeTest, ratio]
  exact congrArg Except.ok combine

/-- The genuine finite sample is accepted from validated geometric data, a
validated theta tape, and its own final interval arithmetic. -/
theorem sampleDBox_eq_of_trace {t : ℕ} {j : ℤ} {geo : GeometryBoxes}
    (geometryOk : geometryBoxes t j = .ok geo) (nomeTest : nomeShort geo.nome = true)
    {sums : ThetaPartialBox} (thetaTrace : ThetaTrace t geo.nome 43 sums)
    {theta out : Rectangle} (ratio : thetaRatioStage t sums = .ok theta)
    (combine : combineDBox geo.derivative geo.rate theta = out) :
    sampleDBox t j = .ok out :=
  sampleDBox_eq_of_quotient geometryOk nomeTest (thetaRatioBox_eq_of_trace thetaTrace ratio) combine

end KiwiLean.R400.FourierSampleTape
