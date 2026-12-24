import KiwiLean.R199.CrossingIntegral
import KiwiLean.R199.Bonferroni
import KiwiLean.R199.RunningBound
import KiwiLean.R199.SingleHit

/-!
# R199: bound on the pre-crossing average

All constants are uniform in the chosen set of primes up to y. Small
scales are discarded using the unit bound on the sign, and at the
remaining scales the two-term sieve polynomial incurs a uniform
vanishing error. The pair integral is then bounded by transport.
-/

namespace KiwiLean.R199.Crossing

open Finset MeasureTheory Real Filter
noncomputable section

private def early (d : ℝ) := (Set.Iic d).indicator (fun _ : ℝ => (2:ℝ))

private theorem early_int {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 1) :
    IntervalIntegrable (early d) volume 0 1 ∧ (∫ t in 0..1, early d t) = 2*d := by
  constructor
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((integrableOn_const (measure_Icc_lt_top (μ := volume) (a := (0:ℝ)) (b := 1)).ne).indicator
        measurableSet_Iic)
  have he : Set.Iic d ∩ Set.Icc 0 1 = Set.Icc 0 d := by
    ext x; exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hd'⟩⟩
  rw [early,intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic,he,
    setIntegral_const,Real.volume_real_Icc,sub_zero,max_eq_left hd,smul_eq_mul,mul_comm]

private theorem uniform_error {d : ℝ} (hd : 0 < d) :
    ∀ᶠ y : ℝ in atTop, ∀ t : ℝ, d ≤ t →
      1/scale y t ≤ d ∧ 2*((Nat.primesLE ⌊scale y t⌋₊).card:ℝ)/scale y t ≤ 2*d := by
  have H : ∀ᶠ X : ℝ in atTop, 1/X ≤ d ∧ 2*((Nat.primesLE ⌊X⌋₊).card:ℝ)/X ≤ 2*d := by
    filter_upwards [((tendsto_nat_floor_atTop (α := ℝ)).eventually (eventually_few_primes hd)),
      ((show Tendsto (fun z : ℝ => z) atTop atTop from tendsto_id).const_div_atTop (1:ℝ)).eventually (ge_mem_nhds hd),
      eventually_gt_atTop (0:ℝ)] with X hc hX pos
    refine ⟨hX,(div_le_iff₀ pos).mpr ?_⟩
    linarith [mul_le_mul_of_nonneg_left (Nat.floor_le pos.le) hd.le]
  obtain ⟨X,hX⟩ := eventually_atTop.1 H
  have hf : Tendsto (fun y => scale y d) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_log_atTop.atTop_mul_const hd)
  filter_upwards [hf.eventually (eventually_ge_atTop X),eventually_gt_atTop (1:ℝ)] with y hy ly
  exact fun t ht => hX _ (hy.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (log_pos ly).le)))

private theorem average_bound {d y : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hy : 1 < y)
    (err : ∀ t : ℝ, d ≤ t →
      1/scale y t ≤ d ∧ 2*((Nat.primesLE ⌊scale y t⌋₊).card:ℝ)/scale y t ≤ 2*d)
    {P : Finset ℕ} (sub : P ⊆ Nat.primesLE ⌊y⌋₊) (hm : 2*mass P ≤ 1+d) :
    (∫ t in 0..1, |(Sign.mark P).avg (scale y t)|) ≤ pairAverage P y + 5*d := by
  have hi := ((Sign.mark P).scaled_integrable hy zero_le_one).abs
  obtain ⟨hp,he⟩ := integral_pair hy sub
  obtain ⟨hk,he'⟩ := early_int hd.le hd'
  have hu := hp.add (intervalIntegrable_const (c := 3*d))
  have pw (t : ℝ) (_ : t ∈ Set.Icc 0 1) :
      |(Sign.mark P).avg (scale y t)| ≤
        1-I₁ P (scale y t)+I₂ P (scale y t)/2 + 3*d + early d t := by
    have low : I₁ P (scale y t) ≤ 1+d :=
      (mul_le_mul_of_nonneg_left (mass_mono (filter_subset _ _)) (by norm_num : (0:ℝ) ≤ 2)).trans hm
    have nn : 0 ≤ I₂ P (scale y t) := mul_nonneg (by norm_num) (sum_nonneg
      fun p _ => mul_nonneg (by positivity) (mass_nonneg _))
    have xp : 0 < scale y t := exp_pos _
    by_cases h : t ≤ d
    · rw [early,Set.indicator_of_mem (Set.mem_Iic.mpr h)]
      linarith [(Sign.mark P).avg_abs_le_one xp]
    · rw [early,Set.indicator_of_notMem (mt Set.mem_Iic.mp h)]
      obtain ⟨r,s⟩ := err t (not_le.mp h).le
      obtain ⟨lo,up⟩ := basic (fun p hp => Nat.prime_of_mem_primesLE (sub hp)) xp
      exact abs_le.mpr ⟨by linarith,by linarith⟩
  apply (intervalIntegral.integral_mono_on zero_le_one hi (hu.add hk) pw).trans_eq
  rw [intervalIntegral.integral_add hu hk,intervalIntegral.integral_add hp intervalIntegrable_const,
    he,he',intervalIntegral.integral_const,smul_eq_mul]
  ring

private theorem approx (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ P ⊆ Nat.primesLE ⌊y⌋₊, |2*mass P - 1| ≤ 2/y →
      1 < y ∧ ∃ d : ℝ, d ≤ 1/100 ∧ |2*mass P-1| ≤ d ∧
        (∫ t in 0..1, |(Sign.mark P).avg (scale y t)|) + 64/log y + 6*d ≤ pairAverage P y + ε := by
  let d := min (ε/12) (1/100)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have d₁ : d ≤ 1/100 := min_le_right _ _
  have d₂ : d ≤ ε/12 := min_le_left _ _
  filter_upwards [uniform_error hd,eventually_gt_atTop (1:ℝ),
    ((show Tendsto (fun z : ℝ => z) atTop atTop from tendsto_id).const_div_atTop (2:ℝ)).eventually (ge_mem_nhds hd),
    (tendsto_log_atTop.const_div_atTop 64).eventually (ge_mem_nhds hd)] with y err hy ey el
  change 2/y ≤ d at ey
  change 64/log y ≤ d at el
  intro P sub hm
  have av := average_bound hd (by linarith) hy err sub (by linarith [(abs_le.mp hm).2])
  exact ⟨hy,d,d₁,hm.trans ey,by linarith⟩

theorem preaverage (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ P ⊆ Nat.primesLE ⌊y⌋₊, |2*mass P - 1| ≤ 2/y →
      let E := ∫ t in 0..1, |(Sign.mark P).avg (scale y t)|
      (tau P y ≤ 3/10 → E ≤ 2*(1-a)-a*(tau P y)^2/2-lam P y/12+ε) ∧
      (tau P y ≤ 2*log 2-1 → E ≤ 2*(1-a)-a*(tau P y)^2/2+ε) ∧
      (2*log 2-1 ≤ tau P y → E ≤ 1-(2*a-1)*exp (tau P y/2)+ε) := by
  filter_upwards [approx ε hε] with y H P sub hm
  obtain ⟨hy,d,d₁,hm',av⟩ := H P sub hm
  obtain ⟨sm,mid,lg⟩ := pair_bounds hy d₁ sub hm'
  dsimp only
  exact ⟨fun h => by linarith [sm h],fun h => by linarith [mid h],fun h => by linarith [lg h]⟩

theorem preaverage_mid (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ y : ℝ in atTop, ∀ P ⊆ Nat.primesLE ⌊y⌋₊, |2*mass P - 1| ≤ 2/y →
      tau P y ≤ 2*log 2-1 →
        (∫ t in 0..1, |(Sign.mark P).avg (scale y t)|) ≤
          2*(1-a)-a*(tau P y)^2/2-lam P y/20+ε := by
  filter_upwards [approx ε hε] with y H P sub hm ht
  obtain ⟨hy,d,d₁,h,av⟩ := H P sub hm
  obtain ⟨lo,up⟩ := abs_le.mp h
  have two : 2*mass P ≤ 2 := by linarith
  have ha := clip_bound hy (fun p hp => Nat.prime_of_mem_primesLE (sub hp)) two h
  have hc := clip_small hy ((abs_nonneg _).trans h) sub two (by linarith) ht
  have hl : 1/2 ≤ a*exp (-(tau P y/2)) := by
    rw [a,← exp_add,← log_le_iff_le_exp (by norm_num),one_div,log_inv]
    linarith
  have hb : 1/20 ≤ (2*mass P-tau P y)*(a-1/2) := by
    have hu : 6/10 ≤ 2*mass P - tau P y := by linarith [log_two_lt_d9]
    linarith [mul_le_mul hu (by linarith [a_lower] : 1/10 ≤ a - 1/2) (by norm_num) (by linarith)]
  linarith [mul_le_mul_of_nonneg_right hb (lam_nonneg P y),
    mul_nonneg (sub_nonneg.mpr hl) (lam_nonneg P y)]

end
end KiwiLean.R199.Crossing
