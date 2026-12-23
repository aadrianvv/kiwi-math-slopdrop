import KiwiLean.R404.Dec23GPSHomogeneousZones
import KiwiLean.R404.Dec23GPSFiniteRecurrence

/-! Scale-correct price of one physical site, including the first four
shells. Counting the sites later changes the per-site weight a^(-n) to
(4/a)^n, where a=2^(5/4), exactly the pivotal time exponent. -/
noncomputable section
open Real Set Function Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Classical
namespace KiwiLean.R404.Triangular.GPSLocal
open GPSMarks

def innerWeight (a : ℝ) (p q : Bias) (i j n : ℕ) :=
  q.val*(a^i/a^j)*(a^8/a^n)*normalized a p q 0 (n-3)*normalized a p q i (n-3)*normalized a p q (n+2) j

theorem innerWeight_pos {a : ℝ} (ha : 0<a) (p q : Bias) (i j n : ℕ) : 0≤ innerWeight a p q i j n := by
  have N (b c : ℕ) : 0≤normalized a p q b c := zero_le_one.trans (le_max_left _ _)
  dsimp only [innerWeight]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg q.property.1 (by positivity)) (by positivity))
    (N _ _)) (N _ _)) (N _ _)

theorem fee_weight (p q : Bias) (a : ℝ) (ha : 1≤a) (i j n : ℕ) (x : Site) :
    shellFee p q x (2^n) (2^i) (2^j)≤ innerWeight a p q i j n := by
  let X:=normalized a p q
  have ap : 0<a := zero_lt_one.trans_le ha
  have ge (h l : ℕ) : 1≤X h l := le_max_left _ _
  have g0 (h l : ℕ) : 0≤X h l := zero_le_one.trans (ge _ _)
  have f : 4*2^n=2^(n+2) := by rw [pow_add,mul_comm];rfl
  by_cases cut : 16≤2^n
  · have hn : 3≤n := by
      by_contra! h
      interval_cases n <;> norm_num at cut
    have H : (2:ℕ)^n/8=2^(n-3) := by
      conv_lhs => rw [show n=(n-3)+3 by omega,pow_add]
      exact Nat.mul_div_cancel _ (by decide)
    have hpos : 1≤(2:ℕ)^(n-3) := Nat.one_le_pow _ _ (by decide)
    rw [shellFee,ite_eq_left cut,H,f,armZone_price p q 0]
    change q.val*dyadic p q i (n-3)*_*dyadic p q (n+2) j≤_
    have yy := (raw_center p q x _ hpos).trans (dyadic_bound a p q ap 0 (n-3))
    have cx := dyadic_bound a p q ap i (n-3)
    have cz := dyadic_bound a p q ap (n+2) j
    have aw : a^(n-3)*a^3=a^n := by rw [←pow_add,Nat.sub_add_cancel hn]
    calc
      _ ≤ q.val*(a^i/a^(n-3)*X i (n-3))*(a^0/a^(n-3)*X 0 (n-3))*(a^(n+2)/a^j*X (n+2) j) := by
        apply mul_le_mul _ cz (measureReal_nonneg)
          (mul_nonneg (mul_nonneg q.property.1 (mul_nonneg (by positivity) (g0 _ _))) (mul_nonneg (by positivity) (g0 _ _)))
        apply mul_le_mul (mul_le_mul_of_nonneg_left cx q.property.1) yy measureReal_nonneg
          (mul_nonneg q.property.1 (mul_nonneg (by positivity) (g0 _ _)))
      _ = _ := by
        dsimp only [innerWeight]; change _ = _*X 0 (n-3)*X i (n-3)*X (n+2) j
        rw [pow_add,←aw];field_simp <;> ring
  · have hn : n≤3 := by
      by_contra! h
      exact cut (show (2:ℕ)^4≤2^n from Nat.pow_le_pow_right (by decide) h)
    rw [shellFee,ite_eq_right cut,f,armZone_price p q 0]
    change q.val*dyadic p q (n+2) j≤_
    have aa : a^(n+2)≤a^i*(a^8/a^n) := by
      rw [←mul_div_assoc,le_div_iff₀ (pow_pos ap _),←pow_add,←pow_add]
      exact pow_le_pow_right₀ ha (by omega)
    have A : a^(n+2)/a^j≤(a^i/a^j)*(a^8/a^n) := by
      calc _ ≤ (a^i*(a^8/a^n))/a^j := div_le_div_of_nonneg_right aa (pow_nonneg ap.le _)
           _ = _ := by ring
    have base := mul_le_mul_of_nonneg_left ((dyadic_bound a p q ap (n+2) j).trans
      (mul_le_mul_of_nonneg_right A (g0 _ _))) q.property.1
    refine base.trans ?_
    have H := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le (ge 0 (n-3)) (ge i (n-3)))
      (mul_nonneg (mul_nonneg (mul_nonneg q.property.1 (by positivity : 0≤a^i/a^j)) (by positivity : 0≤a^8/a^n)) (g0 (n+2) j))
    dsimp only [innerWeight];dsimp only [X] at H base ⊢
    linarith only [H]

theorem counted_weight (a : ℝ) (p q : Bias) (i j n : ℕ) :
    25*4^n*innerWeight a p q i j n =
    (25*a^8*q.val*(a^i/a^j))*((4/a)^n*normalized a p q 0 (n-3)*normalized a p q i (n-3)*normalized a p q (n+2) j) := by
  rw [div_pow];unfold innerWeight;ring
#print axioms fee_weight
end KiwiLean.R404.Triangular.GPSLocal
