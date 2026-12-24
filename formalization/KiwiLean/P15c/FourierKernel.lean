module

public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Data.Fintype.BigOperators

/-!
Finite Fourier projection and an averaged maximal estimate for interval sums.
Write Sₙ(z) = 1 + z + … + zⁿ⁻¹. For |z| = 1 the identity
|Sₙ| = |Sₙ₊ᵢ − Sᵢ| bounds h times the squared maximum over n ≤ h
by four times the sum of |Sᵢ|² over i < 2h. Orthogonality then suffices.
-/

@[expose] public section
namespace KiwiLean.P15c.Fourier
open Finset
open scoped ComplexConjugate
noncomputable section

variable {N h : ℕ} {ζ : ℂ}

lemma orthogonal (hζ : IsPrimitiveRoot ζ N) {a b : ℕ} (ha : a < N) (hb : b < N) :
    ∑ t ∈ range N, (ζ ^ t) ^ a * conj ((ζ ^ t) ^ b) = if a = b then (N : ℂ) else 0 := by
  have hn := hζ.norm'_eq_one (by omega)
  have hconj (i : ℕ) : conj ((ζ ^ b) ^ i) = conj (ζ ^ b) ^ i := map_pow _ _ _
  simp_rw [← pow_mul, mul_comm _ a, mul_comm _ b, pow_mul, hconj, ← mul_pow]
  split_ifs with he
  · subst b
    simp [-map_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hn]
  · have hn₁ : ζ ^ a * conj (ζ ^ b) ≠ 1 := by
      intro heq
      have hh := congrArg (· * ζ ^ b) heq
      rw [mul_assoc, mul_comm (conj _), Complex.mul_conj] at hh
      simp only [Complex.normSq_eq_norm_sq, norm_pow, hn, one_pow, Complex.ofReal_one,
        mul_one, one_mul] at hh
      exact he (hζ.pow_inj ha hb hh)
    rw [geom_sum_eq hn₁, mul_pow, ← map_pow, ← pow_mul, ← pow_mul,
      mul_comm a N, mul_comm b N, pow_mul, pow_mul, hζ.pow_eq_one]
    simp

def partialSum (z : ℂ) (i : ℕ) := ∑ k ∈ range i, z ^ k

private lemma parseval (hζ : IsPrimitiveRoot ζ N) {i : ℕ} (hi : i ≤ N) :
    ∑ t ∈ range N, ‖partialSum (ζ ^ t) i‖ ^ 2 = (i : ℝ) * N := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    partialSum, map_sum, sum_mul_sum]
  rw [sum_comm]
  have h : ∀ a ∈ range i, ∑ t ∈ range N, ∑ b ∈ range i,
      (ζ ^ t) ^ a * conj ((ζ ^ t) ^ b) = (N : ℂ) := by
    intro a ha
    rw [sum_comm]
    have aux : ∀ b ∈ range i, ∑ t ∈ range N, (ζ ^ t) ^ a * conj ((ζ ^ t) ^ b) =
        if a = b then (N : ℂ) else 0 :=
      fun b hb => orthogonal hζ ((mem_range.mp ha).trans_le hi) ((mem_range.mp hb).trans_le hi)
    rw [sum_congr rfl aux]
    simp [ha]
  rw [sum_congr rfl h]
  simp

private lemma shifted (z : ℂ) (n i : ℕ) :
    partialSum z (n + i) = partialSum z n + z ^ n * partialSum z i := by
  simp [partialSum, sum_range_add, pow_add, mul_sum]

private lemma shift_bound {z : ℂ} (hz : ‖z‖ = 1) {n : ℕ} (hn : n ≤ h) :
    (h : ℝ) * ‖partialSum z n‖ ^ 2 ≤ 4 * ∑ i ∈ range (2 * h), ‖partialSum z i‖ ^ 2 := by
  let f := fun i => ‖partialSum z i‖ ^ 2
  have hs (i : ℕ) : f n ≤ 2 * f (n + i) + 2 * f i := by
    have hu := norm_sub_le (partialSum z (n + i)) (z ^ n * partialSum z i)
    rw [shifted, add_sub_cancel_right, norm_mul, norm_pow, hz, one_pow, one_mul, ← shifted] at hu
    have hsq := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hu
    dsimp [f]
    linarith only [hsq, sq_nonneg (‖partialSum z (n + i)‖ - ‖partialSum z i‖)]
  have he := sum_le_sum (s := range h) (fun i _ => hs i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at he
  have hmono (k : ℕ) (hk : k ≤ 2 * h) :
      ∑ i ∈ range k, f i ≤ ∑ i ∈ range (2 * h), f i :=
    sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun i _ _ => sq_nonneg _)
  have h₁ := hmono (n+h) (by omega)
  rw [sum_range_add] at h₁
  have h₂ : 0 ≤ ∑ i ∈ range n, f i := sum_nonneg fun i _ => sq_nonneg _
  change (h : ℝ) * f n ≤ 4 * ∑ i ∈ range (2*h), f i
  linarith only [he, h₁, h₂, hmono h (by omega)]

def peak (h : ℕ) (z : ℂ) : ℝ :=
  (range (h+1)).sup' (by simp) fun i => ‖partialSum z i‖

lemma le_peak (z : ℂ) {i : ℕ} (hi : i ≤ h) : ‖partialSum z i‖ ≤ peak h z :=
  le_sup' (fun k => ‖partialSum z k‖) (mem_range.mpr (Nat.lt_succ_of_le hi))

lemma peak_nonneg (z : ℂ) (h : ℕ) : 0 ≤ peak h z :=
  (norm_nonneg _).trans (le_peak z (Nat.zero_le h))

private lemma peak_eq (z : ℂ) (h : ℕ) : ∃ n ≤ h, peak h z = ‖partialSum z n‖ := by
  obtain ⟨i, hi, he⟩ := exists_mem_eq_sup' (by simp : (range (h+1)).Nonempty)
    (fun k => ‖partialSum z k‖)
  exact ⟨i, Nat.le_of_lt_succ (mem_range.mp hi), he⟩

private lemma peak_le {z : ℂ} (hz : ‖z‖ = 1) (h : ℕ) : peak h z ≤ h := by
  obtain ⟨n, hn, he⟩ := peak_eq z h
  rw [he, partialSum]
  refine (norm_sum_le _ _).trans ?_
  simpa [norm_pow, hz] using (Nat.cast_le (α := ℝ)).mpr hn

private lemma peak_second_moment (hζ : IsPrimitiveRoot ζ N) (hh : 0 < h) (hhN : 2*h ≤ N) :
    ∑ t ∈ range N, peak h (ζ ^ t) ^ 2 ≤ 16 * (h : ℝ) * N := by
  have hn := hζ.norm'_eq_one (by omega)
  have ht (t : ℕ) : (h : ℝ) * peak h (ζ ^ t) ^ 2 ≤
      4 * ∑ i ∈ range (2 * h), ‖partialSum (ζ ^ t) i‖ ^ 2 := by
    obtain ⟨i, hi, he⟩ := peak_eq (ζ ^ t) h
    rw [he]
    exact shift_bound (by rw [norm_pow, hn, one_pow]) hi
  have hs := sum_le_sum (s := range N) fun t _ => ht t
  rw [← mul_sum, ← mul_sum, sum_comm] at hs
  have hi (i : ℕ) (hi : i ∈ range (2 * h)) :
      ∑ t ∈ range N, ‖partialSum (ζ ^ t) i‖ ^ 2 ≤ (2 * h : ℕ) * (N : ℝ) := by
    have hi' := (mem_range.mp hi).le
    rw [parseval hζ (hi'.trans hhN)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi') (Nat.cast_nonneg _)
  have hi' := sum_le_sum hi
  rw [sum_const, card_range, nsmul_eq_mul] at hi'
  push_cast at hi'
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hh)
  linarith only [hs, hi']

lemma peak_moment (hζ : IsPrimitiveRoot ζ N) (hh : 0 < h) (hhN : 2*h ≤ N)
    {s : ℕ} (hs : 2 ≤ s) :
    ∑ t ∈ range N, peak h (ζ ^ t) ^ s ≤ 16 * (h : ℝ) ^ (s-1) * N := by
  have hn := hζ.norm'_eq_one (by omega)
  have ht (t : ℕ) : peak h (ζ ^ t) ^ s ≤ (h : ℝ) ^ (s-2) * peak h (ζ ^ t) ^ 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hs, pow_add]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact pow_le_pow_left₀ (peak_nonneg _ _) (peak_le (by rw [norm_pow, hn, one_pow]) _) _
  have h₁ := sum_le_sum (s := range N) fun t _ => ht t
  rw [← mul_sum] at h₁
  refine h₁.trans ((mul_le_mul_of_nonneg_left (peak_second_moment hζ hh hhN)
    (by positivity : 0 ≤ (h : ℝ) ^ (s-2))).trans_eq ?_)
  rw [show s-1 = s-2+1 by omega, pow_succ]
  ring

/-- Only convexity inside each window of length h is needed. -/
lemma interval_le {z : ℂ} (hz : ‖z‖ = 1) {r : ℕ} {S : Finset ℕ}
    (hS : ∀ a ∈ S, r ≤ a ∧ a < r + h)
    (hc : ∀ a ∈ S, ∀ b ∈ S, ∀ x, a ≤ x → x ≤ b → x ∈ S) :
    ‖∑ x ∈ S, z ^ x‖ ≤ peak h z := by
  rcases S.eq_empty_or_nonempty with he | he
  · simpa [he] using peak_nonneg z h
  let a := S.min' he
  let b := S.max' he
  have ha : a ∈ S := S.min'_mem he
  have hb : b ∈ S := S.max'_mem he
  have hs : S = Ico a (b+1) := by
    ext x
    rw [mem_Ico, Nat.lt_succ_iff]
    exact ⟨fun hx => ⟨S.min'_le x hx, S.le_max' x hx⟩, fun hx => hc a ha b hb x hx.1 hx.2⟩
  have hlen : b+1-a ≤ h := by have := hS a ha; have := hS b hb; omega
  rw [hs, sum_Ico_eq_sum_range]
  simp_rw [pow_add, ← mul_sum, norm_mul, norm_pow, hz, one_pow, one_mul]
  exact le_peak z hlen

end
end KiwiLean.P15c.Fourier
