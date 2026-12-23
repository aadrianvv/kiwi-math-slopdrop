import KiwiLean.S0007.CorridorDuplicateSwitch

/-! Finite last-switch inequalities. A coarse 1/20 side mass already
suffices at the manuscript's threshold, with room for rounding in the
common-neighbor cap. -/
namespace KiwiLean.S0007
theorem corridor_margin_arithmetic (n t r u M J K P Q : ℝ)
    (hn : 10^40≤n) (ht : 0≤t) (htn : t^2=n)
    (hr : 0≤r) (hrs : r≤4260*t) (hrn : r≤n) (hu : u≤3*t)
    (hm : 0<M) (hm' : M≤n^2) (hj : 0≤J) (hj' : J≤n^2)
    (hk : 2*K≤n^3) (hp : n^2/20≤P) (hq : n^2/20≤Q)
    (hdeg : M-J≤r^2+2*r*(2*u+3)+4*u) :
    (1≤r → n*(M-J)*(J+2*r)<r*(P*Q-2*K)) ∧
    (r=0 → n*(M-J)<((1/3:ℝ)*P*Q)/M) := by
  have npos : 0<n := by linarith
  have tlarge : 10^9≤t := by
    by_contra! h
    have H := mul_nonneg (sub_nonneg.mpr h.le) (show 0≤10^9+t by positivity)
    nlinarith only [H,htn,hn]
  have np : 0≤n^2/20 := by positivity
  have prod := mul_le_mul hp hq np (np.trans hp)
  have hprod : n^4/400≤P*Q := by nlinarith only [prod]
  have n3 : n^3≤n^4/800 := by
    nlinarith only [mul_nonneg (pow_nonneg npos.le 3) (show 0≤n-800 by linarith)]
  have left : n^4/800≤P*Q-2*K := by linarith only [hprod,n3,hk]
  have num : 12900*t<n/800 := by
    have H := mul_pos (show 0<t by linarith) (show 0<t-10320000 by linarith)
    nlinarith only [H,htn]
  have rN : J+2*r≤3*n^2 := by
    nlinarith only [hj',hrn,mul_nonneg npos.le (show 0≤n-1 by linarith)]
  constructor
  · intro rpos
    have d : M-J≤4300*r*t := by
      have A := mul_le_mul_of_nonneg_left hrs hr
      have B := mul_le_mul_of_nonneg_left hu hr
      have C := mul_nonneg (sub_nonneg.mpr rpos) ht
      have D := mul_nonneg hr (show 0≤t-1 by linarith)
      nlinarith only [A,B,C,D,hdeg,hu]
    have bound : n*(M-J)*(J+2*r)≤12900*r*t*n^3 := by
      have one := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d npos.le)
        (show 0≤J+2*r by positivity)
      have two := mul_le_mul_of_nonneg_left rN (show 0≤n*(4300*r*t) by positivity)
      nlinarith only [one,two]
    have less := mul_lt_mul_of_pos_left num (mul_pos (show 0<r by linarith) (pow_pos npos 3))
    exact bound.trans_lt (lt_of_lt_of_le (by nlinarith only [less] : 12900*r*t*n^3<r*(n^4/800))
      (mul_le_mul_of_nonneg_left left hr))
  · rintro rfl
    have d : M-J≤12*t := by nlinarith only [hdeg,hu]
    apply (lt_div_iff₀ hm).mpr
    have one := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left d npos.le) hm.le
    have two := mul_le_mul_of_nonneg_left hm' (show 0≤n*(12*t) by positivity)
    have num' : 12*t<n/1200 := by linarith
    have less := mul_lt_mul_of_pos_left num' (pow_pos npos 3)
    nlinarith only [one,two,less,hprod]

#print axioms corridor_margin_arithmetic
end KiwiLean.S0007
