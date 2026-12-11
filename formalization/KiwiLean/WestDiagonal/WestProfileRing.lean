import Mathlib.Tactic.Ring

namespace KiwiLean.Wave56_7
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- Aggregated exact weights of accepted marked profile leaves. This
polynomial is kept separate from the proof that the tally has these
coefficients. The indeterminates represent the two free-gap factors,
the saturated gap, the one- and two-letter gaps, and the descent marker. -/
def countedProfilePolynomial {K : Type*} [CommRing K] (A Q R z v x : K) : K :=
  21 * A * Q^4 * x +
  70 * A * Q^4 * x^2 +
  17 * A * Q^4 * x^3 +
  4 * A * Q^4 * v * x^3 +
  4 * A * Q^4 * z * x^3 +
  4 * A * Q^4 * R * x^3 +
  13 * A * Q^5 * x +
  11 * A * Q^5 * x^2 +
  2 * A * Q^5 * v * x^2 +
  7 * A * Q^5 * z * x +
  29 * A * Q^5 * z * x^2 +
  7 * A * Q^5 * z * x^3 +
  1 * A * Q^5 * z * v * x^2 +
  1 * A * Q^5 * z * v * x^3 +
  1 * A * Q^5 * z^2 * x^2 +
  1 * A * Q^5 * z^2 * x^3 +
  2 * A * Q^5 * R * x^2 +
  1 * A * Q^5 * R * z * x^2 +
  1 * A * Q^5 * R * z * x^3 +
  3 * A * Q^6 * x +
  1 * A * Q^6 * v * x +
  1 * A * Q^6 * v * x^2 +
  2 * A * Q^6 * z * x +
  2 * A * Q^6 * z * x^2 +
  1 * A * Q^6 * z^2 * x^2 +
  295 * A^2 * Q^3 * x^2 +
  960 * A^2 * Q^3 * x^3 +
  231 * A^2 * Q^3 * x^4 +
  168 * A^2 * Q^3 * v * x^3 +
  174 * A^2 * Q^3 * v * x^4 +
  168 * A^2 * Q^3 * z * x^3 +
  174 * A^2 * Q^3 * z * x^4 +
  168 * A^2 * Q^3 * R * x^3 +
  174 * A^2 * Q^3 * R * x^4 +
  370 * A^2 * Q^4 * x^2 +
  318 * A^2 * Q^4 * x^3 +
  142 * A^2 * Q^4 * v * x^3 +
  198 * A^2 * Q^4 * z * x^2 +
  880 * A^2 * Q^4 * z * x^3 +
  202 * A^2 * Q^4 * z * x^4 +
  62 * A^2 * Q^4 * z * v * x^3 +
  62 * A^2 * Q^4 * z * v * x^4 +
  62 * A^2 * Q^4 * z^2 * x^3 +
  62 * A^2 * Q^4 * z^2 * x^4 +
  142 * A^2 * Q^4 * R * x^3 +
  62 * A^2 * Q^4 * R * z * x^3 +
  62 * A^2 * Q^4 * R * z * x^4 +
  169 * A^2 * Q^5 * x^2 +
  57 * A^2 * Q^5 * v * x^2 +
  57 * A^2 * Q^5 * v * x^3 +
  113 * A^2 * Q^5 * z * x^2 +
  113 * A^2 * Q^5 * z * x^3 +
  57 * A^2 * Q^5 * z^2 * x^3 +
  427 * A^3 * Q^2 * x^3 +
  1205 * A^3 * Q^2 * x^4 +
  252 * A^3 * Q^2 * x^5 +
  344 * A^3 * Q^2 * v * x^4 +
  396 * A^3 * Q^2 * v * x^5 +
  344 * A^3 * Q^2 * z * x^4 +
  396 * A^3 * Q^2 * z * x^5 +
  344 * A^3 * Q^2 * R * x^4 +
  396 * A^3 * Q^2 * R * x^5 +
  1080 * A^3 * Q^3 * x^3 +
  831 * A^3 * Q^3 * x^4 +
  606 * A^3 * Q^3 * v * x^4 +
  573 * A^3 * Q^3 * z * x^3 +
  2568 * A^3 * Q^3 * z * x^4 +
  531 * A^3 * Q^3 * z * x^5 +
  246 * A^3 * Q^3 * z * v * x^4 +
  246 * A^3 * Q^3 * z * v * x^5 +
  246 * A^3 * Q^3 * z^2 * x^4 +
  246 * A^3 * Q^3 * z^2 * x^5 +
  606 * A^3 * Q^3 * R * x^4 +
  246 * A^3 * Q^3 * R * z * x^4 +
  246 * A^3 * Q^3 * R * z * x^5 +
  854 * A^3 * Q^4 * x^3 +
  302 * A^3 * Q^4 * v * x^3 +
  302 * A^3 * Q^4 * v * x^4 +
  578 * A^3 * Q^4 * z * x^3 +
  578 * A^3 * Q^4 * z * x^4 +
  302 * A^3 * Q^4 * z^2 * x^4 +
  73 * A^4 * Q * x^4 +
  181 * A^4 * Q * x^5 +
  24 * A^4 * Q * x^6 +
  68 * A^4 * Q * v * x^5 +
  106 * A^4 * Q * v * x^6 +
  68 * A^4 * Q * z * x^5 +
  106 * A^4 * Q * z * x^6 +
  68 * A^4 * Q * R * x^5 +
  106 * A^4 * Q * R * x^6 +
  542 * A^4 * Q^2 * x^4 +
  328 * A^4 * Q^2 * x^5 +
  414 * A^4 * Q^2 * v * x^5 +
  284 * A^4 * Q^2 * z * x^4 +
  1248 * A^4 * Q^2 * z * x^5 +
  212 * A^4 * Q^2 * z * x^6 +
  158 * A^4 * Q^2 * z * v * x^5 +
  158 * A^4 * Q^2 * z * v * x^6 +
  158 * A^4 * Q^2 * z^2 * x^5 +
  158 * A^4 * Q^2 * z^2 * x^6 +
  414 * A^4 * Q^2 * R * x^5 +
  158 * A^4 * Q^2 * R * z * x^5 +
  158 * A^4 * Q^2 * R * z * x^6 +
  774 * A^4 * Q^3 * x^4 +
  302 * A^4 * Q^3 * v * x^4 +
  302 * A^4 * Q^3 * v * x^5 +
  538 * A^4 * Q^3 * z * x^4 +
  538 * A^4 * Q^3 * z * x^5 +
  302 * A^4 * Q^3 * z^2 * x^5 +
  35 * A^5 * Q * x^5 +
  12 * A^5 * Q * x^6 +
  36 * A^5 * Q * v * x^6 +
  18 * A^5 * Q * z * x^5 +
  75 * A^5 * Q * z * x^6 +
  8 * A^5 * Q * z * x^7 +
  13 * A^5 * Q * z * v * x^6 +
  13 * A^5 * Q * z * v * x^7 +
  13 * A^5 * Q * z^2 * x^6 +
  13 * A^5 * Q * z^2 * x^7 +
  36 * A^5 * Q * R * x^6 +
  13 * A^5 * Q * R * z * x^6 +
  13 * A^5 * Q * R * z * x^7 +
  119 * A^5 * Q^2 * x^5 +
  57 * A^5 * Q^2 * v * x^5 +
  57 * A^5 * Q^2 * v * x^6 +
  88 * A^5 * Q^2 * z * x^5 +
  88 * A^5 * Q^2 * z * x^6 +
  57 * A^5 * Q^2 * z^2 * x^6 +
  1 * A^6 * Q * x^6 +
  1 * A^6 * Q * v * x^6 +
  1 * A^6 * Q * v * x^7 +
  1 * A^6 * Q * z * x^6 +
  1 * A^6 * Q * z * x^7 +
  1 * A^6 * Q * z^2 * x^7

def eulerianDerivative4 {K : Type*} [CommRing K] (A x : K) : K :=
  24 * A^5 * x^4 - 60 * A^4 * x^4 + 60 * A^4 * x^3 + 50 * A^3 * x^4 - 100 * A^3 * x^3 + 50 * A^3 * x^2 - 15 * A^2 * x^4 + 45 * A^2 * x^3 - 45 * A^2 * x^2 + 15 * A^2 * x + A * x^4 - 4 * A * x^3 + 6 * A * x^2 - 4 * A * x + A

def eulerianDerivative5 {K : Type*} [CommRing K] (A x : K) : K :=
  120 * A^6 * x^5 - 360 * A^5 * x^5 + 360 * A^5 * x^4 + 390 * A^4 * x^5 - 780 * A^4 * x^4 + 390 * A^4 * x^3 - 180 * A^3 * x^5 + 540 * A^3 * x^4 - 540 * A^3 * x^3 + 180 * A^3 * x^2 + 31 * A^2 * x^5 - 124 * A^2 * x^4 + 186 * A^2 * x^3 - 124 * A^2 * x^2 + 31 * A^2 * x - A * x^5 + 5 * A * x^4 - 10 * A * x^3 + 10 * A * x^2 - 5 * A * x + A

def eulerianDerivative6 {K : Type*} [CommRing K] (A x : K) : K :=
  720 * A^7 * x^6 - 2520 * A^6 * x^6 + 2520 * A^6 * x^5 + 3360 * A^5 * x^6 - 6720 * A^5 * x^5 + 3360 * A^5 * x^4 - 2100 * A^4 * x^6 + 6300 * A^4 * x^5 - 6300 * A^4 * x^4 + 2100 * A^4 * x^3 + 602 * A^3 * x^6 - 2408 * A^3 * x^5 + 3612 * A^3 * x^4 - 2408 * A^3 * x^3 + 602 * A^3 * x^2 - 63 * A^2 * x^6 + 315 * A^2 * x^5 - 630 * A^2 * x^4 + 630 * A^2 * x^3 - 315 * A^2 * x^2 + 63 * A^2 * x + A * x^6 - 6 * A * x^5 + 15 * A * x^4 - 20 * A * x^3 + 15 * A * x^2 - 6 * A * x + A

/-- Exact polynomial check, with z = 2t clearing the only denominator
in the gap factors. The linear and quadratic n-weights have already
been written in terms of consecutive Eulerian EGF derivatives. -/
theorem countedProfilePolynomial_eq {K : Type*} [CommRing K] (A t x : K) :
    6 * countedProfilePolynomial A (1-x+x*A)
      (A-1-2*t-2*(1+x)*t^2) (2*t) (2*(1+x)*t^2) x =
    26*x*eulerianDerivative6 A x +
    x*(x+1)*(30*t*eulerianDerivative6 A x + 90*eulerianDerivative5 A x) +
    (x^3+x)*(12*t^2*eulerianDerivative6 A x + 78*t*eulerianDerivative5 A x +
      106*eulerianDerivative4 A x) +
    x^2*(48*t^2*eulerianDerivative6 A x + 312*t*eulerianDerivative5 A x +
      412*eulerianDerivative4 A x) := by
  unfold countedProfilePolynomial eulerianDerivative4 eulerianDerivative5 eulerianDerivative6
  ring

#print axioms countedProfilePolynomial_eq
end KiwiLean.Wave56_7
