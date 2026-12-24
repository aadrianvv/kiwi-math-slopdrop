import KiwiLean.R411.KernelPartition

/-! # Smooth approximations of a truncated power

Integrating an arbitrary continuous transition from zero to one gives
a test between the truncated powers at its two ends. This allows the
transition to depend on the unknown maximizing function.
-/
noncomputable section
namespace KiwiLean.R411.Collar
open Set MeasureTheory intervalIntegral

structure Transition (V : ℝ → ℝ) (p q : ℝ) : Prop where
  continuous : Continuous V
  range : ∀ t, V t ∈ Icc 0 1
  left : ∀ t ≤ p, V t = 0
  right : ∀ t ≥ q, V t = 1

def ramp : ℕ → ℝ → (ℝ → ℝ) → ℝ → ℝ
  | 0, _, V, x => V x
  | m+1, p, V, x => ((m:ℝ)+1) * ∫ t in p..x, ramp m p V t

variable {V : ℝ → ℝ} {p q x : ℝ} {m : ℕ}

theorem smooth_ramp (hc : Continuous V) (m : ℕ) (p : ℝ) :
    ContDiff ℝ m (ramp m p V) ∧ ∀ x, iteratedDeriv m (ramp m p V) x = m.factorial * V x := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero,contDiff_zero,iteratedDeriv_zero,Nat.factorial_zero,
      Nat.cast_one,one_mul]
    exact ⟨hc,fun _ => rfl⟩
  | succ m ih =>
    have hh := ih.1.continuous
    have hd (x : ℝ) : HasDerivAt (ramp (m+1) p V) (((m:ℝ)+1)*ramp m p V x) x :=
      (integral_hasDerivAt_right (hh.intervalIntegrable p x)
        hh.stronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt).const_mul _
    have he : deriv (ramp (m+1) p V) = fun x => ((m:ℝ)+1)*ramp m p V x :=
      funext fun x => (hd x).deriv
    constructor
    · rw [smooth_succ,he]
      exact ⟨fun x => (hd x).differentiableAt,contDiff_const.mul ih.1⟩
    · intro x
      rw [iteratedDeriv_succ',he,iteratedDeriv_const_mul_field,ih.2,Nat.factorial_succ]
      push_cast
      ring

private theorem power_integral (p x : ℝ) (m : ℕ) :
    ((m:ℝ)+1) * (∫ t in p..x, (t-p)^m) = (x-p)^(m+1) := by
  rw [integral_comp_sub_right (fun u => u^m) p,integral_pow,sub_self,
    zero_pow (Nat.succ_ne_zero m),sub_zero,mul_div_cancel₀ _ (by positivity)]

theorem Transition.bounds (hv : Transition V p q) (hp : p ≤ q) (m : ℕ) (x : ℝ) :
    (x ≤ p → ramp m p V x = 0) ∧ 0 ≤ ramp m p V x ∧
    (p ≤ x → ramp m p V x ≤ (x-p)^m) ∧ (q ≤ x → (x-q)^m ≤ ramp m p V x) := by
  induction m generalizing x with
  | zero =>
    simp only [ramp,pow_zero]
    exact ⟨hv.left x,(hv.range x).1,fun _ => (hv.range x).2,fun hx => (hv.right x hx).ge⟩
  | succ m ih =>
    have hc := (smooth_ramp hv.continuous m p).1.continuous
    have hz (hx : x ≤ p) : ramp (m+1) p V x = 0 := by
      have hh : (∫ t in p..x, ramp m p V t) = ∫ _ in p..x, (0:ℝ) := by
        apply integral_congr
        rw [uIcc_of_ge hx]
        exact fun t ht => (ih t).1 ht.2
      rw [ramp,hh,intervalIntegral.integral_zero,mul_zero]
    refine ⟨hz,?_,?_,?_⟩
    · rcases le_total x p with h|h
      · exact (hz h).ge
      rw [ramp]
      exact mul_nonneg (by positivity) (integral_nonneg h (fun t _ => (ih t).2.1))
    · intro hx
      rw [ramp,←power_integral]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact integral_mono_on hx (hc.intervalIntegrable _ _)
        ((continuous_id.sub continuous_const).pow _ |>.intervalIntegrable _ _)
        (fun t ht => (ih t).2.2.1 ht.1)
    · intro hx
      rw [ramp,←power_integral,←integral_add_adjacent_intervals
        (hc.intervalIntegrable p q) (hc.intervalIntegrable q x)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine le_trans ?_ (le_add_of_nonneg_left (integral_nonneg hp (fun t _ => (ih t).2.1)))
      exact integral_mono_on hx ((continuous_id.sub continuous_const).pow _ |>.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _) (fun t ht => (ih t).2.2.2 ht.1)

theorem Transition.sandwich (hv : Transition V p q) (hp : p ≤ q) (hm : 0 < m) (x : ℝ) :
    (max (x-q) 0)^m ≤ ramp m p V x ∧ ramp m p V x ≤ (max (x-p) 0)^m := by
  obtain ⟨hz,hn,hu,hl⟩ := hv.bounds hp m x
  constructor
  · rcases le_total q x with h|h
    · rw [max_eq_left (sub_nonneg.mpr h)]
      exact hl h
    · rw [max_eq_right (sub_nonpos.mpr h),zero_pow hm.ne']
      exact hn
  · rcases le_total p x with h|h
    · rw [max_eq_left (sub_nonneg.mpr h)]
      exact hu h
    · rw [max_eq_right (sub_nonpos.mpr h),zero_pow hm.ne',hz h]

#print axioms Transition.sandwich
#print axioms smooth_ramp
end KiwiLean.R411.Collar
