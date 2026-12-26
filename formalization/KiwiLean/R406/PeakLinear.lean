import KiwiLean.R406.Peak

/-! The upper translation envelope of a positive profile is exponential
on each half-axis. A sequence approaching the extremum at one unit shift
then converges, after normalization, to the corresponding exponential. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set MeasureTheory Real Filter
open scoped ENNReal Topology ComplexConjugate

private theorem linear_on_positive {f : ℝ → ℝ} (hf : Monotone f)
    (h : ∀ (n : ℕ) (x : ℝ), f (n*x) = n * f x) {t : ℝ} (ht : 0 ≤ t) :
    f t = f 1 * t := by
  have H (m : ℕ) : f m = m * f 1 := by simpa using h m 1
  have V : Tendsto (fun n : ℕ => (⌊t * (n:ℝ)⌋₊ : ℝ) / n) atTop (𝓝 t) :=
    (tendsto_nat_floor_mul_div_atTop ht).comp tendsto_natCast_atTop_atTop
  have T : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have B := (V.add T).const_mul (f 1)
  simp only [add_zero] at B
  apply le_antisymm
  · apply ge_of_tendsto B
    filter_upwards [eventually_gt_atTop 0] with n hn
    have q := hf (Nat.lt_floor_add_one (t * n)).le
    rw [mul_comm t, h, ← Nat.cast_add_one, H, Nat.cast_add_one] at q
    rw [←add_div,←mul_div_assoc,le_div_iff₀ (by positivity : 0 < (n:ℝ))]
    rw [mul_comm t]
    linarith
  · apply le_of_tendsto (V.const_mul (f 1))
    filter_upwards [eventually_gt_atTop 0] with n hn
    have q := hf (Nat.floor_le (mul_nonneg ht (Nat.cast_nonneg n)))
    rw [mul_comm t,h,H] at q
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    rw [mul_comm t]
    linarith

namespace Profile
variable {k F : ℝ → ℝ} (p : Profile k F)
include p

lemma log_peak_mono : Monotone (fun u => log (peak F u)) :=
  fun _ _ h => log_le_log (p.peak_pos _) (p.peak_mono h)

lemma log_peak_nat (n : ℕ) (u : ℝ) :
    log (peak F (n*u)) = n * log (peak F u) := by
  rw [p.peak_nat, log_pow]

lemma peak_exponential {a : ℝ} (d : a = 1 ∨ a = -1) {t : ℝ} (ht : 0 ≤ t) :
    peak F (t*a) = exp (log (peak F a) * t) := by
  apply log_injOn_pos (p.peak_pos _) (exp_pos _)
  rw [log_exp]
  rcases d with rfl | rfl
  · rw [mul_one]
    exact linear_on_positive p.log_peak_mono p.log_peak_nat ht
  · have H : Monotone (fun u => -log (peak F (-u))) :=
      fun _ _ h => neg_le_neg (p.log_peak_mono (neg_le_neg h))
    have R (n : ℕ) (u : ℝ) :
        -log (peak F (-(n*u))) = (n:ℝ) * -log (peak F (-u)) := by
      rw [← mul_neg, p.log_peak_nat,mul_neg]
    simpa [mul_neg,neg_mul] using linear_on_positive H R ht

lemma peak_at_translate {a : ℝ} (d : a = 1 ∨ a = -1)
    {s : ℕ → ℝ} (hs : Tendsto (fun n => ratio F a (s n)) atTop (𝓝 (peak F a)))
    {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => ratio F (t*a) (s n)) atTop (𝓝 (peak F (t*a))) := by
  obtain ⟨m,hm⟩ := exists_nat_gt t
  have P := (p.ratio_nat hs m).div_const (peak F ((m-t)*a))
  have J : peak F a ^ m / peak F ((m-t)*a) = peak F (t*a) := by
    rw [←p.peak_nat,p.peak_exponential d (Nat.cast_nonneg m),
      p.peak_exponential d (sub_nonneg.mpr hm.le),p.peak_exponential d ht, ←exp_sub]
    ring_nf
  rw [J] at P
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le P tendsto_const_nhds ?_
    (fun n => p.ratio_le _ _)
  intro n
  apply (div_le_iff₀ (p.peak_pos _)).mpr
  rw [show (m:ℝ)*a = t*a + (m-t)*a by ring, p.ratio_add]
  exact mul_le_mul_of_nonneg_left (p.ratio_le _ _) (p.ratio_pos _ _).le

lemma translated_limit {a : ℝ} (d : a = 1 ∨ a = -1)
    {s : ℕ → ℝ} (hs : Tendsto (fun n => ratio F a (s n)) atTop (𝓝 (peak F a)))
    (t : ℝ) :
    Tendsto (fun n => ratio F (t*a) (s n)) atTop (𝓝 (exp (log (peak F a) * t))) := by
  rcases le_total 0 t with ht | ht
  · rw [←p.peak_exponential d ht]
    exact p.peak_at_translate d hs ht
  · have L := p.peak_at_translate d (p.ratio_translate hs (t*a)) (neg_nonneg.mpr ht)
    rw [p.peak_exponential d (neg_nonneg.mpr ht),mul_neg, exp_neg] at L
    have H := L.inv₀ (inv_ne_zero (exp_pos _).ne')
    simpa [ratio,neg_mul] using H

end Profile
end KiwiLean.R406
