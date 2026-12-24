import BoundedEulerFromRadial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
namespace KiwiLean.P3a
open Filter MeasureTheory
open scoped BigOperators Topology Interval

noncomputable def intervalCesaro (f : ℝ→ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∫ x in (0:ℝ)..(n:ℝ), f x

theorem intervalCesaro_bound (f : ℝ→ℝ) (M : ℝ) (hM : 0≤M)
    (hf : ∀ t, ‖f t‖≤M) (n : ℕ) : ‖intervalCesaro f n‖≤M := by
  by_cases hn : n=0
  · subst n; simpa [intervalCesaro] using hM
  have H := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=0) (b:=(n:ℝ)) (fun t _ => hf t)
  rw [sub_zero,abs_of_nonneg (Nat.cast_nonneg n)] at H
  unfold intervalCesaro
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  calc
    _ ≤ (n:ℝ)⁻¹ * (M*n) := mul_le_mul_of_nonneg_left H (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = _ := by
      have hp : (n:ℝ) ≠ 0 := by exact_mod_cast hn
      field_simp

theorem intervalCesaro_shift_bound (f : ℝ→ℝ) (hfc : Continuous f) (M b : ℝ)
    (hf : ∀ t, ‖f t‖≤M) (n : ℕ) :
    ‖intervalCesaro (fun t => f (t-b)) n - intervalCesaro f n‖ ≤ (2*M*|b|)/(n:ℝ) := by
  unfold intervalCesaro
  rw [intervalIntegral.integral_comp_sub_right, zero_sub, ← mul_sub]
  have hA := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hfc.intervalIntegrable (-b) ((n:ℝ)-b)) (hfc.intervalIntegrable ((n:ℝ)-b) (n:ℝ))
  have hB := intervalIntegral.integral_add_adjacent_intervals (μ:=volume)
    (hfc.intervalIntegrable (-b) 0) (hfc.intervalIntegrable 0 (n:ℝ))
  rw [← hA] at hB
  have he : (∫ x in -b..(n:ℝ)-b, f x) - (∫ x in (0:ℝ)..(n:ℝ), f x) =
    (∫ x in -b..(0:ℝ), f x) - (∫ x in (n:ℝ)-b..(n:ℝ), f x) := by linarith
  rw [he,norm_mul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  have h₁ := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:= -b) (b:=0) (fun t _ => hf t)
  have h₂ := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:= (n:ℝ)-b) (b:=(n:ℝ)) (fun t _ => hf t)
  have N := le_trans (norm_sub_le (∫ x in -b..(0:ℝ), f x) (∫ x in (n:ℝ)-b..(n:ℝ), f x))
    (add_le_add h₁ h₂)
  rw [show (0:ℝ)-(-b)=b by ring, show (n:ℝ)-((n:ℝ)-b)=b by ring] at N
  exact (mul_le_mul_of_nonneg_left N (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq
    (by rw [div_eq_mul_inv]; ring)

theorem intervalCesaro_tendsto_shift_zero (f : ℝ→ℝ) (hfc : Continuous f) (M b : ℝ)
    (hf : ∀ t, ‖f t‖≤M) :
    Tendsto (fun n => intervalCesaro (fun t => f (t-b)) n - intervalCesaro f n)
      atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (intervalCesaro_shift_bound f hfc M b hf)
    (tendsto_const_div_atTop_nhds_zero_nat (2*M*|b|))

theorem intervalCesaro_tendsto_of_tendsto (f : ℝ→ℝ) (hfc : Continuous f) (a : ℝ)
    (hf : Tendsto f atTop (𝓝 a)) : Tendsto (intervalCesaro f) atTop (𝓝 a) := by
  let u (n : ℕ) := ∫ x in (n:ℝ)..(n+1:ℝ), f x
  have he : Tendsto u atTop (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply tendsto_order.2
    constructor
    · intro t ht
      exact Eventually.of_forall fun _ => ht.trans_le (norm_nonneg _)
    · intro ε hε
      have HH := (tendsto_order.1 (tendsto_iff_norm_sub_tendsto_zero.mp hf)).2 (ε/2)
        (by positivity)
      obtain ⟨B,hB⟩ := eventually_atTop.1 HH
      obtain ⟨T,hT⟩ := exists_nat_ge B
      filter_upwards [eventually_ge_atTop T] with n hn
      have hb : (∫ x in (n:ℝ)..(n+1:ℝ), a) = a := by simp
      change ‖(∫ x in (n:ℝ)..(n+1:ℝ), f x) - a‖<ε
      rw [← hb,← intervalIntegral.integral_sub
        (hfc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=ε/2) ?_).trans_lt ?_
      · intro t ht
        rw [Set.uIoc_of_le (by linarith)] at ht
        have hle : (n:ℝ) ≤ t := ht.1.le
        exact (hB t ((hT.trans (by exact_mod_cast hn)).trans hle)).le
      · rw [show (n+1:ℝ)-(n:ℝ)=1 by ring, abs_one, mul_one]
        linarith
  have H := he.cesaro
  have hh (n : ℕ) : intervalCesaro f n = (n:ℝ)⁻¹ * ∑ i ∈ Finset.range n, u i := by
    unfold intervalCesaro u
    congr 1
    have H := intervalIntegral.sum_integral_adjacent_intervals_Ico
      (μ:=volume) (f:=f) (a:=fun k : ℕ => (k:ℝ)) (Nat.zero_le n)
      (fun k _ => hfc.intervalIntegrable _ _)
    simpa only [Nat.Ico_zero_eq_range,Nat.cast_zero,Nat.cast_succ] using H.symm
  rw [funext hh]
  exact H

#print axioms intervalCesaro_tendsto_shift_zero
#print axioms intervalCesaro_tendsto_of_tendsto
end KiwiLean.P3a
