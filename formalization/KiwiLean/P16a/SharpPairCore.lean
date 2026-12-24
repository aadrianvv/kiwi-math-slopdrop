module

public import Mathlib.NumberTheory.Chebyshev

/-! Compare paired prime ranks via differences of θ. Dividing by the
extreme logarithms in each interval avoids any inversion of li. -/

@[expose] public section
namespace KiwiLean.P16a.SharpPair
open Finset Real Chebyshev
open scoped Nat.Prime
noncomputable section

def count (x : ℝ) : ℝ := π ⌊x⌋₊

variable {x y X E : ℝ}

lemma count_mono : Monotone count := by
  intro u v huv
  have h := card_le_card (Nat.primesLE_mono (Nat.floor_mono huv))
  rw [Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting] at h
  exact Nat.cast_le.mpr h

/-- Bounding each prime weight on a real interval by its endpoints. -/
lemma log_bounds (hx : 0 < x) (hxy : x ≤ y) :
    (count y - count x)*log x ≤ theta y - theta x ∧
    theta y - theta x ≤ (count y - count x)*log y := by
  let S := (Nat.primesLE ⌊y⌋₊) \ (Nat.primesLE ⌊x⌋₊)
  have hs := Nat.primesLE_mono (Nat.floor_mono hxy)
  have hc : (S.card:ℝ) = count y - count x := by
    unfold S count
    rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs),
      Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]
  have hp (p) (hp : p ∈ S) : x ≤ (p:ℝ) ∧ (p:ℝ) ≤ y := by
    obtain ⟨hl,hu⟩ := mem_sdiff.mp hp
    obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp hl
    have hu' : ⌊x⌋₊ < p := lt_of_not_ge fun h => hu (Nat.mem_primesLE.mpr ⟨h,hp'⟩)
    exact ⟨(Nat.lt_floor_add_one x).le.trans (by exact_mod_cast hu'),
      (Nat.cast_le.mpr hle).trans (Nat.floor_le (hx.le.trans hxy))⟩
  rw [theta_eq_sum_primesLE,theta_eq_sum_primesLE,← sum_sdiff_eq_sub hs,← hc,
    ← nsmul_eq_mul,← nsmul_eq_mul,← sum_const,← sum_const]
  exact ⟨sum_le_sum fun p h => log_le_log hx (hp p h).1,
    sum_le_sum fun p h => log_le_log (hx.trans_le (hp p h).1) (hp p h).2⟩

/-- If xy ≥ X², the longer interval also wins after dividing by the
largest log on the right and the smallest log on the left. -/
lemma compare_main (hx : 0 < x) (hl : 2 ≤ log x) (h₁ : x ≤ X) (h₂ : X ≤ y)
    (hp : X^2 ≤ x*y) : (X-x)/log x ≤ (y-X)/log y := by
  have hX := hx.trans_le h₁
  have hy := hX.trans_le h₂
  have hu : 1 ≤ y/X := (one_le_div hX).mpr h₂
  have ht := log_le_sub_one_of_pos (zero_lt_one.trans_le hu)
  rw [log_div hy.ne' hX.ne'] at ht
  have hh := log_le_log (pow_pos hX 2) hp
  rw [log_pow,log_mul hx.ne' hy.ne'] at hh
  push_cast at hh
  have hlog : log y ≤ y/X * log x := by
    linarith only [ht,hh,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  have he : (X-x)*(y/X) ≤ y-X := by
    rw [← mul_div_assoc,div_le_iff₀ hX]
    linarith only [hp]
  have hxl : 0 < log x := by linarith
  have hyl := hxl.trans_le (log_le_log hx (h₁.trans h₂))
  rw [div_le_div_iff₀ hxl hyl]
  exact (mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr h₁)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right he hxl.le)

lemma compare (hx : 0 < x) (hl : 2 ≤ log x) (h₁ : x ≤ X) (h₂ : X ≤ y)
    (hp : X^2 ≤ x*y) (he : 0 ≤ E)
    (hx' : |theta x-x| ≤ E) (hy' : |theta y-y| ≤ E) (hX' : |theta X-X| ≤ E) :
    2*count X - 4*E ≤ count x + count y := by
  have hX := hx.trans_le h₁
  have hy := hl.trans (log_le_log hx (h₁.trans h₂))
  have hu : count X - count x - 2*E ≤ (X-x)/log x := by
    rw [le_div_iff₀ (by linarith)]
    linarith only [(log_bounds hx h₁).1,(abs_le.mp hx').1,(abs_le.mp hX').2,
      mul_le_mul_of_nonneg_right hl he,he]
  have hv : (y-X)/log y ≤ count y - count X + 2*E := by
    rw [div_le_iff₀ (by linarith)]
    linarith only [(log_bounds hX h₂).2,(abs_le.mp hy').1,(abs_le.mp hX').2,
      mul_le_mul_of_nonneg_right hy he,he]
  linarith only [hu,hv,compare_main hx hl h₁ h₂ hp]

end
end KiwiLean.P16a.SharpPair
