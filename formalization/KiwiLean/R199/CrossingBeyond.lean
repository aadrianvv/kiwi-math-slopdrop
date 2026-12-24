import KiwiLean.R199.CrossingPenalty
import KiwiLean.R199.RunningBound

/-!
# R199: exclusion past the cube-root alignment regime

For a crossing with negligible low mass, the late-spectrum deficit
strictly decreases the absolute average on [1.7,3a]. The remaining
subinterval [b,1.7] costs only the ordinary late-spectrum bound.
-/

namespace KiwiLean.R199.Crossing

open Finset Filter Real Upper MeasureTheory
noncomputable section

private theorem floor_lower {X d : ℝ} (xp : 0 < X) (xn : 0 < ⌊X⌋₊) (hd : 0 ≤ d)
    (h : Sign) (lo : -d ≤ h.mean ⌊X⌋₊) : -d ≤ h.avg X := by
  have P : (0:ℝ) < ⌊X⌋₊ := by exact_mod_cast xn
  rw [Sign.mean,le_div_iff₀ P] at lo
  rw [Sign.avg,le_div_iff₀ xp]
  exact (mul_le_mul_of_nonpos_left (Nat.floor_le xp.le) (neg_nonpos.mpr hd)).trans lo

private theorem absolute_bound :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ y : ℝ in atTop, ∀ h : Sign,
      (∀ p ∈ h.negPrimes ⌊y⌋₊, R ≤ (p:ℝ)) →
      |2*mass (h.negPrimes ⌊y⌋₊) - 1| ≤ 2/y →
      tau (h.negPrimes ⌊y⌋₊) y ≤ 1/10000000 →
      ∀ t : ℝ, b ≤ t → t ≤ 3*a →
        |h.avg (scale y t)| ≤ hallD+3/10000000 ∧
        (1.7 ≤ t → |h.avg (scale y t)| ≤ hallD-1/30000) := by
  obtain ⟨R,rp,ext⟩ := extension_range (show 0 < (0.01:ℝ) by norm_num)
  obtain ⟨N₀,late⟩ := eventually_atTop.mp (late_spectrum (show (0:ℝ) < 1/10000000 by norm_num))
  refine ⟨R,rp,?_⟩
  filter_upwards [ext,eventually_ge_atTop (200:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 10000),
    (tendsto_nat_floor_atTop (α := ℝ)).eventually (eventually_ge_atTop N₀),
    (tendsto_nat_floor_atTop (α := ℝ)).eventually (eventually_gt_atTop 1)]
    with y e huge lng floor one h large hit small t lo hi
  have hy : 1 < y := by linarith
  have ht : 1 ≤ t := (by unfold b; linarith [a_pos] : 1 ≤ b).trans lo
  have ht' := hi.trans three_a_two.le
  let N := ⌊scale y t⌋₊
  let Q := (h.truncated N).negPrimes N
  have yn : ⌊y⌋₊ ≤ N := Nat.floor_mono (scaled_order hy ht ht').1
  have hn : 1 < N := lt_of_lt_of_le one yn
  have np := zero_lt_one.trans hn
  have xe : 2/y ≤ (0.01:ℝ) := (div_le_iff₀ (zero_lt_one.trans hy)).mpr (by linarith)
  have hlo : (0.495:ℝ) ≤ mass (h.negPrimes ⌊y⌋₊) := by linarith [(abs_le.mp (hit.trans xe)).1]
  have hhi : 2*mass (h.negPrimes ⌊y⌋₊) ≤ 1.01 := by linarith [(abs_le.mp (hit.trans xe)).2]
  have square := pow_le_pow_left₀ (by linarith [mass_nonneg (h.negPrimes ⌊y⌋₊)]) hhi 2
  have pos : h.avg (scale y t) ≤ 0.6 := by
    have cap := I₂_cap (P := h.negPrimes ⌊y⌋₊)
      (fun p hp => Nat.prime_of_mem_primesLE (mem_filter.mp hp).1) (scale y t)
    linarith [(e h large hit t ht ht').2.2]
  have key : -hallD-3/10000000 + 2*deficit N Q ≤ h.mean N := by
    have sp := late N (le_trans floor yn) _ (h.truncated_late N)
    have early : 2*mass (h.early N) ≤ 1/10000000 := (cube_charge hy hi h).trans small
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < N by positivity)
    rw [h.mean_mul_neg np]
    unfold alpha at sp
    unfold Q
    linarith [h.truncate_size N,mul_le_mul_of_nonneg_left early (Nat.cast_nonneg N)]
  constructor
  · exact abs_le.mpr ⟨floor_lower (scale_pos _ _) np (by linarith [hallD_precise])
      h (by linarith [deficit_nonneg N Q]), by linarith [hallD_precise]⟩
  · intro ht₀
    have strict : 1/40000 ≤ deficit N Q := crossing_penalty hy lng ht₀ hi hn h hlo (by linarith)
    exact abs_le.mpr ⟨floor_lower (scale_pos _ _) np (by linarith [hallD_precise])
      h (by linarith), by linarith [hallD_precise]⟩

theorem beyond :
    ∃ η : ℝ, 0 < η ∧ ∃ R : ℝ, 1 ≤ R ∧ ∀ᶠ y : ℝ in atTop, ∀ h : Sign,
      (∀ p ∈ h.negPrimes ⌊y⌋₊, R ≤ (p:ℝ)) →
      |2*mass (h.negPrimes ⌊y⌋₊) - 1| ≤ 2/y →
      tau (h.negPrimes ⌊y⌋₊) y ≤ η →
        (∫ t in b..3*a, |h.avg (scale y t)|) ≤ (3*a-b)*hallD-η := by
  obtain ⟨R,rp,H⟩ := absolute_bound
  refine ⟨1/10000000,by norm_num,R,rp,?_⟩
  filter_upwards [H,eventually_gt_atTop 1] with y est hy h big hit small
  have lo : b ≤ 1.7 := by unfold b; linarith [a_tight.2]
  have hi : 1.7 ≤ 3*a := by linarith [a_tight.1]
  have nz : 0 ≤ 3*a := by linarith
  have H := est h big hit small
  have integral : IntervalIntegrable (fun t => |h.avg (scale y t)|) volume 0 (3*a) :=
    (h.scaled_integrable hy nz).abs
  have h₁ : IntervalIntegrable (fun t => |h.avg (scale y t)|) volume b 1.7 := integral.mono_set (by
    rw [Set.uIcc_of_le lo,Set.uIcc_of_le nz]
    exact Set.Icc_subset_Icc b_pos.le hi)
  have h₂ : IntervalIntegrable (fun t => |h.avg (scale y t)|) volume 1.7 (3*a) := integral.mono_set (by
    rw [Set.uIcc_of_le hi,Set.uIcc_of_le nz]
    exact Set.Icc_subset_Icc_left (by norm_num))
  have p := intervalIntegral.integral_mono_on lo h₁
    (intervalIntegrable_const (c := hallD+3/10000000))
    (fun t ht => (H t ht.1 (ht.2.trans hi)).1)
  have q := intervalIntegral.integral_mono_on hi h₂
    (intervalIntegrable_const (c := hallD-1/30000))
    (fun t ht => (H t (lo.trans ht.1) ht.2).2 ht.1)
  rw [intervalIntegral.integral_const,smul_eq_mul] at p q
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  linarith [a_tight.1,b_pos]

end
end KiwiLean.R199.Crossing
