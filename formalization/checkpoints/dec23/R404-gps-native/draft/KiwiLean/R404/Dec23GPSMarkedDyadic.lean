import KiwiLean.R404.Dec23GPSStaticMixedWord
import KiwiLean.R404.Dec23GPSActualFiniteFee
import KiwiLean.R404.Dec23GPSDyadicPriceAlgebra

noncomputable section
open Real Set Function Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks

theorem marked_dyadic_recurrence (a A : ℝ) (p q : Bias) (ap : 1≤a) (A0 : 1≤A)
    (coef : 25*a^8≤A) (i j : ℕ) (wide : i+5<j)
    (static : (siteLaw p).real (staticEvent (4*2^i) (2^(j-3)))≤A*(a^i/a^j)) :
    normalized a p q i j ≤ A+A*q.val*∑n∈Ico i j,bill a p q i j n :=
  priced_recurrence staticEvent static_dom a A p q (actual_finite_fee p q) ap A0 coef i j wide static

theorem marked_normalized_bound (a A : ℝ) (p q : Bias) (a1 : 1≤a) (a4 : a<4) (A1 : 1≤A)
    (coef : 25*a^8≤A) (short : a^5≤2*A)
    (static : ∀i j,i+5<j→(siteLaw p).real (staticEvent (4*2^i) (2^(j-3)))≤A*(a^i/a^j))
    (J : ℕ) (small : q.val*(4/a)^J*(2*A)^3≤4/a-1) :
    ∀j≤J,∀i,normalized a p q i j≤2*A :=
  priced_normalized staticEvent static_dom a A p q (actual_finite_fee p q) a1 a4 A1 coef short static J small

theorem marked_dyadic_comparison (a A : ℝ) (p q : Bias) (a1 : 1≤a) (a4 : a<4) (A1 : 1≤A)
    (coef : 25*a^8≤A) (short : a^5≤2*A)
    (static : ∀i j,i+5<j→(siteLaw p).real (staticEvent (4*2^i) (2^(j-3)))≤A*(a^i/a^j))
    (J : ℕ) (small : q.val*(4/a)^J*(2*A)^3≤4/a-1) :
    ∀j≤J,∀i,raw p q (2^i) (2^j)≤(a^i/a^j)*(2*A) :=
  priced_comparison staticEvent static_dom a A p q (actual_finite_fee p q) a1 a4 A1 coef short static J small

#print axioms marked_dyadic_comparison
end KiwiLean.R404.Triangular.GPSLocal
