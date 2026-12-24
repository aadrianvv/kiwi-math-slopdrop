import KiwiLean.R199.CrossingCurve

/-!
# Sharp average and the stability penalty at the Hall endpoint

Complete a partial trajectory at its last height. Since the envelope is
nondecreasing, the same integrated estimate holds for every endpoint
between c and b, including b itself.
-/

namespace KiwiLean.R199.Crossing

open Real MeasureTheory
noncomputable section

private theorem curve_integral (q l : ℝ) (ln : 0 ≤ l) :
    (∫ t in 2*a..b, curve q l t) ≤
      b*hallD - 2*(1-a) - J (2*a) + l/20 + (b-2*a)*(q^2/2) := by
  have pos := zero_lt_one.trans one_two_a
  have hj := J_int pos two_a_b.le
  have hg : IntervalIntegrable gamma volume (2*a) b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le two_a_b.le]
    exact gamma_cont
  unfold curve
  rw [intervalIntegral.integral_add ((hj.sub hg).add (hg.const_mul l)) intervalIntegrable_const,
    intervalIntegral.integral_add (hj.sub hg) (hg.const_mul l),
    intervalIntegral.integral_sub hj hg,intervalIntegral.integral_const_mul l gamma,
    intervalIntegral.integral_const,smul_eq_mul,J_eq pos two_a_b.le]
  linarith only [gamma_identity,mul_le_mul_of_nonneg_left gamma_area ln]

namespace Sample

variable {h : Sign} {y e v : ℝ}

private theorem fill (s : Sample h y e) (qu : tau (marks h y) y ≤ 3/10)
    (lo : c ≤ v) (hi : v ≤ b) :
    let q := tau (marks h y) y
    let l := lam (marks h y) y
    (∫ t in 2*a..v, mag h y t) + (b-v)*mag h y v ≤
      (∫ t in 2*a..b, curve q l t) + (b-2*a)*(14*e) := by
  let q := tau (marks h y) y
  let l := lam (marks h y) y
  let G := fun t => curve q l t + 14*e
  have pos := zero_lt_one.trans one_two_a
  have h₀ := two_a_c.le.trans lo
  have int {u w : ℝ} (lu : 2*a ≤ u) (uw : u ≤ w) (wh : w ≤ b) :
      IntervalIntegrable G volume u w := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le uw]
    exact ((curve_cont _ _).add continuousOn_const).mono (Set.Icc_subset_Icc lu wh)
  have hc : IntervalIntegrable (curve q l) volume (2*a) b := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le two_a_b.le]
    exact curve_cont _ _
  have bound : (∫ t in 2*a..v, mag h y t) ≤ ∫ t in 2*a..v, G t :=
    intervalIntegral.integral_mono_on h₀ (mag_int s.hy h pos.le (pos.le.trans h₀))
      (int le_rfl h₀ hi) fun _ ht => s.curve_bound qu ht.1 (ht.2.trans hi)
  have tail : (∫ _t in v..b, mag h y v) ≤ ∫ t in v..b, G t := by
    apply intervalIntegral.integral_mono_on hi intervalIntegrable_const (int h₀ hi le_rfl)
    intro t ht
    apply (s.curve_bound qu h₀ hi).trans
    have le := curve_mono q (lam_nonneg (marks h y) y) ⟨h₀,hi⟩ ⟨h₀.trans ht.1,ht.2⟩ ht.1
    exact add_le_add_left le _
  rw [intervalIntegral.integral_const,smul_eq_mul] at tail
  have total := add_le_add bound tail
  rw [intervalIntegral.integral_add_adjacent_intervals (int le_rfl h₀ hi) (int h₀ hi le_rfl)] at total
  unfold G at total
  rw [intervalIntegral.integral_add hc intervalIntegrable_const,intervalIntegral.integral_const,
    smul_eq_mul] at total
  exact total

private theorem combined (s : Sample h y e) (qu : tau (marks h y) y ≤ 3/10)
    (lo : c ≤ v) (hi : v ≤ b) :
    (∫ t in 0..v, mag h y t) + (b-v)*mag h y v ≤
      b*hallD-(tau (marks h y) y)^2/1000+99*e := by
  have pos := zero_lt_one.trans one_two_a
  have vp := (pos.trans two_a_c).le.trans lo
  have first := s.early_fine qu
  have second := s.fill qu lo hi
  have third := curve_integral (tau (marks h y) y) _ (lam_nonneg (marks h y) y)
  dsimp only at first second
  rw [← intervalIntegral.integral_add_adjacent_intervals (mag_int s.hy h le_rfl pos.le)
    (mag_int s.hy h pos.le vp)]
  have qgap : (b-2*a)/2 + 1/1000 ≤ a/2-1/10 := by unfold b; linarith [a_lower]
  have egap : b-2*a ≤ 1 := by unfold b; linarith [a_pos]
  linarith only [first,second,third,
    mul_le_mul_of_nonneg_right qgap (sq_nonneg (tau (marks h y) y)),
    mul_le_mul_of_nonneg_right egap s.ep.le, s.ep]

theorem fine (s : Sample h y e) (qu : tau (marks h y) y ≤ 3/10) :
    (∫ t in 0..b, mag h y t) ≤ b*hallD-(tau (marks h y) y)^2/1000+100*e := by
  linarith only [s.combined qu c_b.le le_rfl,s.ep]

theorem part (s : Sample h y e) (qu : tau (marks h y) y ≤ 3/10) (lo : c ≤ v) (hi : v ≤ b)
    (run : mag h y v*v ≤ (∫ t in 0..v, mag h y t) + e) :
    mag h y v*b ≤ b*hallD-(tau (marks h y) y)^2/1000+100*e := by
  linarith only [run,s.combined qu lo hi]

end Sample

end
end KiwiLean.R199.Crossing
