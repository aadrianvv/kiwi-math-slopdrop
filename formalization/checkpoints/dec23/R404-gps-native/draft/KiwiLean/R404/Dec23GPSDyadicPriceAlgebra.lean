import KiwiLean.R404.Dec23GPSFiniteFeeCost
import KiwiLean.R404.Dec23GPSArmBootstrap

noncomputable section
open Real Set Function Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks

theorem priced_normalized (event:ℕ→ℕ→Set Config) (dom:∀{S T:ℕ},1≤S→S+1<T→∀w,wildcard 0 S T w (fun _=>false)→w∈event S T) (a A : ℝ) (p q : Bias) (fee:finiteFee p q) (a1 : 1≤a) (a4 : a<4) (A1 : 1≤A)
    (coef : 25*a^8≤A) (short : a^5≤2*A)
    (static : ∀i j,i+5<j→(siteLaw p).real (event (4*2^i) (2^(j-3)))≤A*(a^i/a^j))
    (J : ℕ) (small : q.val*(4/a)^J*(2*A)^3≤4/a-1) :
    ∀j≤J,∀i,normalized a p q i j≤2*A := by
  have ap : 0<a := zero_lt_one.trans_le a1
  exact GPSArms.dyadic_bootstrap (normalized a p q)
    (fun _ _=>zero_le_one.trans (le_max_left _ _)) q.property.1 (zero_lt_one.trans_le A1)
    ((one_lt_div ap).mpr a4) J small (fun i j near=>(normalized_short a a1 p q near).trans short)
    (fun i j h=>priced_recurrence event dom a A p q fee a1 A1 coef i j h (static i j h))

theorem priced_comparison (event:ℕ→ℕ→Set Config) (dom:∀{S T:ℕ},1≤S→S+1<T→∀w,wildcard 0 S T w (fun _=>false)→w∈event S T) (a A : ℝ) (p q : Bias) (fee:finiteFee p q) (a1 : 1≤a) (a4 : a<4) (A1 : 1≤A)
    (coef : 25*a^8≤A) (short : a^5≤2*A)
    (static : ∀i j,i+5<j→(siteLaw p).real (event (4*2^i) (2^(j-3)))≤A*(a^i/a^j))
    (J : ℕ) (small : q.val*(4/a)^J*(2*A)^3≤4/a-1) :
    ∀j≤J,∀i,raw p q (2^i) (2^j)≤(a^i/a^j)*(2*A) := by
  have ap : 0<a := zero_lt_one.trans_le a1
  have bd:=priced_normalized event dom a A p q fee a1 a4 A1 coef short static J small
  intro j hj i
  exact (dyadic_bound a p q ap i j).trans (mul_le_mul_of_nonneg_left (bd j hj i) (by positivity))
#print axioms priced_comparison
end KiwiLean.R404.Triangular.GPSLocal
