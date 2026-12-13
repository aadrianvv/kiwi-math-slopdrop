module

public import KiwiLean.P16a.SharpSumBounds

/-! A finite union bound for the permutation construction. -/

@[expose] public section
namespace KiwiLean.P16a
open Finset

namespace SharpSum

private lemma large_numerical {A B C E F T X n : ℝ} (ha : 0 < A) (hb : 0 < B)
    (hc : 0 ≤ C) (he : 0 ≤ E) (hf : 0 ≤ F) (hx : 0 ≤ X) (hx' : X ≤ 1)
    (hn : 4 ≤ n) (hnt : n ≤ T) (hct : C ≤ T) (het : E ≤ T) (hft : F ≤ T)
    (hgap : T^4 ≤ A) (hid : A*F = B*E) :
    A*B*C*(F/B*X)^4 ≤ 1/(4*n^2) := by
  have ht : 0 < T := by linarith
  have hn' : 0 < n := by linarith
  have hr : F/B = E/A := by rw [div_eq_div_iff hb.ne' ha.ne']; linarith only [hid]
  calc
    _ ≤ A*B*C*(F/B)^4 := by
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (by positivity) hx') _)
        (by positivity)
    _ = F*C*E^3/A^2 := by
      rw [pow_succ,show (F/B)^3 = (E/A)^3 by rw [hr]]
      field_simp
    _ ≤ T*T*T^3/(T^4)^2 := by gcongr
    _ = 1/T^3 := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by
      rw [pow_succ' T 2]
      exact mul_le_mul (hn.trans hnt) (pow_le_pow_left₀ hn'.le hnt _) (by positivity) ht.le)

/-- Use the exact ratio for the d permutation rows, cancel one copy of
the denominator, and count the remaining s-d choices from N-d positions. -/
lemma large {N t s d e : ℕ} (ht : 1 ≤ t) (hn : 1024*t ≤ N)
    (hs : 64*t ≤ s) (hs' : s+64*t ≤ N) (hd : d+e = s+1)
    (hd' : d ≤ s) (he : e ≤ t) :
    term N t s d e ≤ 1 / (4*(N:ℝ)^2) := by
  have hn' : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  have ht' : t ≤ N / 2 := by omega
  have hsn : s ≤ N := by omega
  have h₀ : N ≤ N.choose t := by
    simpa only [Nat.choose_one_right] using choose_mono_half ht ht'
  have h₁ : t.choose e ≤ N.choose t :=
    (Nat.choose_le_choose e (by omega : t ≤ N)).trans (choose_mono_half he ht')
  have h₂ : (N-d).choose (s-d) ≤ N.choose t :=
    (Nat.choose_le_choose _ (Nat.sub_le _ _)).trans (choose_mono_half (by omega) ht')
  have h₃ : s.choose d ≤ N.choose t := by
    rw [← Nat.choose_symm hd']
    exact (Nat.choose_le_choose _ hsn).trans (choose_mono_half (by omega) ht')
  have hid : (N.choose s:ℝ)*s.choose d = (N.choose d:ℝ)*(N-d).choose (s-d) := by
    exact_mod_cast Nat.choose_mul (n := N) hd'
  exact large_numerical (Nat.cast_pos.mpr (Nat.choose_pos hsn))
    (Nat.cast_pos.mpr (Nat.choose_pos (hd'.trans hsn))) (by positivity)
    (by positivity) (by positivity) (by positivity)
    (pow_le_one₀ (by positivity) ((div_le_one hn').mpr (Nat.cast_le.mpr hsn)))
    (by exact_mod_cast (show 4 ≤ N by omega)) (Nat.cast_le.mpr h₀) (Nat.cast_le.mpr h₁)
    (Nat.cast_le.mpr h₂) (Nat.cast_le.mpr h₃) (choose_gap ht hn hs hs') hid

end SharpSum

/-- Uniform in the excess, allowing the excluded fraction of the pool to
decrease with N as long as it covers at least 64 times the excess. -/
theorem sharp_sum {N t L : ℕ} (ht : 1 ≤ t) (hN : 1024*t ≤ N) (hL : L+64*t ≤ N) :
    (∑ s ∈ range (L+1), ∑ e ∈ Icc 1 (min s t),
      let d := s+1-e
      (N.choose s : ℝ) * N.choose d * t.choose e *
        (((s.choose d:ℝ) / N.choose d)*((s:ℝ)/N)^e)^4) < 1 := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (by omega)
  let u := 1 / (4*(N:ℝ)^2)
  have hu : 0 ≤ u := by unfold u; positivity
  have he (s : ℕ) (hs : s ∈ range (L+1)) :
      ∑ e ∈ Icc 1 (min s t), SharpSum.term N t s (s+1-e) e ≤ N*u := by
    refine le_trans (sum_le_sum (g := fun _ => u) ?_) ?_
    · intro e he
      obtain ⟨he,hst⟩ := mem_Icc.mp he
      have := mem_range.mp hs
      by_cases h : 16*s ≤ N
      · exact SharpSum.small (by omega) (by omega) h (by omega) (by omega)
      exact SharpSum.large ht hN (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hu
  refine lt_of_le_of_lt (sum_le_sum he) ?_
  rw [sum_const,nsmul_eq_mul,card_range]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (by omega : L+1 ≤ N)) (by positivity))
  unfold u
  field_simp
  norm_num

end KiwiLean.P16a
