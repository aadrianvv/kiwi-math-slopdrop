import KiwiLean.R199.CrossingClip

/-!
# R199: exact pre-crossing integral of the two-term sieve polynomial

An individual prime contributes its remaining interval length, and
an ordered pair contributes the positive part of 1-s-t.
-/

namespace KiwiLean.R199.Crossing

open Finset MeasureTheory Real
noncomputable section

private def step (s : ℝ) := (Set.Ici s).indicator (fun _ : ℝ => (1:ℝ))

private theorem step_int (s : ℝ) : IntervalIntegrable (step s) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
    ((integrableOn_const (measure_Icc_lt_top (μ := volume) (a := (0:ℝ)) (b := 1)).ne).indicator
      measurableSet_Ici)

private theorem step_value {s : ℝ} (hs : 0 ≤ s) :
    (∫ t in 0..1, step s t) = max (1-s) 0 := by
  have he : Set.Ici s ∩ Set.Icc 0 1 = Set.Icc s 1 := by
    ext x; exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs.trans h.1,h.2⟩⟩
  rw [step,intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici,he,
    setIntegral_const,Real.volume_real_Icc,smul_eq_mul,mul_one]

private theorem one_sum {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) {y : ℝ}
    (hy : 1 < y) (t : ℝ) :
    I₁ P (scale y t) = ∑ p ∈ P, atom p * step (coord y p) t := by
  rw [I₁,← sum_atom,initial,sum_filter]
  refine sum_congr rfl fun p hp => ?_
  simp only [step,Set.indicator,Set.mem_Ici,coord_le hy (pr p hp),mul_ite,mul_one,mul_zero]

private theorem two_sum {P : Finset ℕ} (pr : ∀ p ∈ P, p.Prime) {y : ℝ}
    (hy : 1 < y) (t : ℝ) :
    I₂ P (scale y t) = ∑ p ∈ P, atom p * ∑ q ∈ P, atom q * step (coord y p + coord y q) t := by
  rw [I₂,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have pp : (0:ℝ) < p := by exact_mod_cast (pr p hp).pos
  have add (q : ℕ) (hq : q ∈ P) :
      coord y p + coord y q ≤ t ↔ (q:ℝ) ≤ scale y t/p := by
    have qp : (0:ℝ) < q := by exact_mod_cast (pr q hq).pos
    rw [coord,coord,← add_div,div_le_iff₀ (log_pos hy),← log_mul pp.ne' qp.ne',
      mul_comm t,log_le_iff_le_exp (mul_pos pp qp),mul_comm (p:ℝ),le_div_iff₀ pp,scale]
  rw [mass,initial,sum_filter,mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun q hq => ?_
  simp only [step,Set.indicator,Set.mem_Ici,add q hq,mul_ite,mul_one,mul_zero,atom]
  split <;> ring

theorem integral_I₁_unit {P : Finset ℕ} {y : ℝ} (hy : 1 < y)
    (sub : P ⊆ Nat.primesLE ⌊y⌋₊) :
    IntervalIntegrable (fun t => I₁ P (scale y t)) volume 0 1 ∧
    (∫ t in 0..1, I₁ P (scale y t)) = 2*mass P - ∑ p ∈ P, atom p * coord y p := by
  have pr (p : ℕ) (hp : p ∈ P) := Nat.prime_of_mem_primesLE (sub hp)
  simp_rw [one_sum pr hy]
  have hi (p : ℕ) (_ : p ∈ P) := (step_int (coord y p)).const_mul (atom p)
  constructor
  · refine (IntervalIntegrable.sum P hi).congr (fun t _ => ?_); rw [Finset.sum_apply]
  rw [intervalIntegral.integral_finsetSum hi,← sum_atom,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  rw [intervalIntegral.integral_const_mul,step_value (coord_nonneg hy (pr p hp)),
    max_eq_left (sub_nonneg.mpr (coord_le_one hy (sub hp)))]
  ring

theorem integral_I₂_unit {P : Finset ℕ} {y : ℝ} (hy : 1 < y)
    (pr : ∀ p ∈ P, p.Prime) :
    IntervalIntegrable (fun t => I₂ P (scale y t)) volume 0 1 ∧
    (∫ t in 0..1, I₂ P (scale y t)) =
      ∑ p ∈ P, atom p * ∑ q ∈ P, atom q * max (1-coord y p-coord y q) 0 := by
  simp_rw [two_sum pr hy]
  have hi (p q : ℕ) (_ : q ∈ P) := (step_int (coord y p + coord y q)).const_mul (atom q)
  have he (p : ℕ) (_ : p ∈ P) : IntervalIntegrable (fun t =>
      atom p * ∑ q ∈ P, atom q * step (coord y p + coord y q) t) volume 0 1 := by
    simpa only [Finset.sum_apply] using (IntervalIntegrable.sum P (hi p)).const_mul (atom p)
  constructor
  · refine (IntervalIntegrable.sum P he).congr (fun t _ => ?_); rw [Finset.sum_apply]
  rw [intervalIntegral.integral_finsetSum he]
  refine sum_congr rfl fun p hp => ?_
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (hi p)]
  congr 1
  refine sum_congr rfl fun q hq => ?_
  rw [intervalIntegral.integral_const_mul,step_value (add_nonneg
    (coord_nonneg hy (pr p hp)) (coord_nonneg hy (pr q hq))),sub_add_eq_sub_sub]

theorem integral_pair {P : Finset ℕ} {y : ℝ} (hy : 1 < y)
    (sub : P ⊆ Nat.primesLE ⌊y⌋₊) :
    IntervalIntegrable (fun t => 1-I₁ P (scale y t)+I₂ P (scale y t)/2) volume 0 1 ∧
    (∫ t in 0..1, 1-I₁ P (scale y t)+I₂ P (scale y t)/2) = pairAverage P y := by
  obtain ⟨hi,h₁⟩ := integral_I₁_unit hy sub
  obtain ⟨hj,h₂⟩ := integral_I₂_unit hy (fun p hp => Nat.prime_of_mem_primesLE (sub hp))
  have hk := (intervalIntegrable_const (c := (1:ℝ))).sub hi
  refine ⟨hk.add (hj.div_const 2),?_⟩
  rw [intervalIntegral.integral_add hk (hj.div_const 2),
    intervalIntegral.integral_sub intervalIntegrable_const hi,intervalIntegral.integral_div,
    h₁,h₂,intervalIntegral.integral_const,smul_eq_mul,pairAverage]
  ring

end
end KiwiLean.R199.Crossing
