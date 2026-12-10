module
public import KiwiLean.Wave50_8
public import KiwiLean.Wave50_8FringeError

public section
namespace KiwiLean.Wave50_8
open Wave50_8DivisorLimit
open scoped ArithmeticFunction.Moebius

/-- Sum the three divisor regimes separately, once for each exceptional divisor. -/
theorem relativeError_le_divisor_regimes {n : ℕ} {I : Finset ℕ} {A B C : ℝ}
    (hn : 0 < n) (hβ : 0 < beta n I) (hC : 0 ≤ C)
    (hid : (n : ℝ) * betaCycle n I - beta n I =
      ∑ d ∈ nonidentityDivisors n, correction beta n I d)
    (hcomp : ∀ d ∈ nonidentityDivisors n,
      (beta (n/d) (scaledCuts d I) : ℝ) / beta n I ≤
        (if d = 2 then A else 0) + (if d = 3 then B else 0) + C)
    (hB : 0 ≤ B) :
    relativeError beta betaCycle n I ≤ (if 2 ∣ n then A else 0) + B + n*C := by
  classical
  have hp : (0 : ℝ) < beta n I := by exact_mod_cast hβ
  have hc : (nonidentityDivisors n).card ≤ n := by
    calc
      _ ≤ (Finset.Icc 1 n).card := Finset.card_le_card fun d hd => by
        obtain ⟨h,_,h'⟩ := mem_nonidentityDivisors_iff.mp hd
        exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_of_dvd hn h⟩
      _ = n := by simp
  have hterm (d : ℕ) : |correction beta n I d| ≤ (beta (n/d) (scaledCuts d I) : ℝ) := by
    have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    simp only [correction, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (beta (n/d) (scaledCuts d I)))]
    exact mul_le_of_le_one_left (Nat.cast_nonneg _) hμ
  unfold relativeError
  conv_lhs => rw [← div_self hp.ne']
  rw [← sub_div, hid, abs_div, abs_of_pos hp]
  calc
    _ ≤ (∑ d ∈ nonidentityDivisors n, |correction beta n I d|) / beta n I :=
      div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hp.le
    _ ≤ ∑ d ∈ nonidentityDivisors n, ((if d = 2 then A else 0) + (if d = 3 then B else 0) + C) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      simp only [← div_eq_mul_inv]
      exact Finset.sum_le_sum fun d hd => (div_le_div_of_nonneg_right (hterm d) hp.le).trans (hcomp d hd)
    _ ≤ _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_const, nsmul_eq_mul]
      have h2 : 2 ∈ nonidentityDivisors n ↔ 2 ∣ n := by simp [mem_nonidentityDivisors_iff, hn.ne']
      rw [if_congr h2 rfl rfl]
      gcongr
      · split <;> first | exact le_rfl | assumption
/-- In a deep fine path the trivial sampled sets cost at most a cubic inverse.
The possible half-size and third-size terms each occur once. -/
theorem deep_pointwise_of_comparisons {n K : ℕ} {I : Finset ℕ}
    (hn : 3 < n) (hfine : n^3 ≤ K * beta n I)
    (hid : (n : ℝ) * betaCycle n I - beta n I =
      ∑ d ∈ nonidentityDivisors n, correction beta n I d)
    (hcomp : ∀ d ∈ nonidentityDivisors n, let S := beta (n/d) (scaledCuts d I)
      S = 1 ∨ (d = 2 ∧ (n-3)*S ≤ beta n I) ∨
        (d = 3 ∧ n^2*S ≤ K*beta n I) ∨ (4 ≤ d ∧ n^3*S ≤ K*beta n I)) :
    relativeError beta betaCycle n I ≤
      (if 2 ∣ n then 1 / ((n : ℝ)-3) else 0) + (2*K : ℝ)/(n : ℝ)^2 := by
  have hnR : (3 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hpos := beta_pos n I
  have hf : (0 : ℝ) < beta n I := by exact_mod_cast hpos
  have hA : (0 : ℝ) ≤ 1/((n : ℝ)-3) := by positivity
  have hB : (0 : ℝ) ≤ (K : ℝ)/(n : ℝ)^2 := by positivity
  have hC : (0 : ℝ) ≤ (K : ℝ)/(n : ℝ)^3 := by positivity
  apply (relativeError_le_divisor_regimes (A := 1/((n : ℝ)-3)) (B := K/(n : ℝ)^2)
    (C := K/(n : ℝ)^3) (by omega) hpos hC hid ?_ hB).trans
  · apply le_of_eq
    field_simp
    ring
  intro d hd
  let S := beta (n/d) (scaledCuts d I)
  change (S : ℝ) / beta n I ≤ _
  have h2 : 0 ≤ (if d=2 then 1/((n : ℝ)-3) else 0) := by split <;> positivity
  have h3 : 0 ≤ (if d=3 then (K : ℝ)/(n : ℝ)^2 else 0) := by split <;> positivity
  rcases hcomp d hd with h | ⟨rfl,h⟩ | ⟨rfl,h⟩ | ⟨_,h⟩
  · have h' : S = 1 := h
    rw [h']
    have hq : (1 : ℝ) / beta n I ≤ K/(n : ℝ)^3 := by
      apply (div_le_div_iff₀ hf (by positivity)).mpr
      simpa only [one_mul] using (show (n : ℝ)^3 ≤ K * (beta n I : ℝ) by exact_mod_cast hfine)
    linarith
  · have hq : (S : ℝ)/beta n I ≤ 1/((n : ℝ)-3) := by
      apply (div_le_div_iff₀ hf (by linarith)).mpr
      rw [one_mul, mul_comm]
      exact_mod_cast (by simpa only [Nat.cast_mul, Nat.cast_sub (show 3 ≤ n by omega), Nat.cast_ofNat] using
        (show (((n-3)*S : ℕ) : ℝ) ≤ beta n I by exact_mod_cast h) : ((n : ℝ)-3) * S ≤ beta n I)
    norm_num
    simpa only [one_div] using hq.trans (le_add_of_nonneg_right hC)
  · have hq : (S : ℝ)/beta n I ≤ K/(n : ℝ)^2 := by
      apply (div_le_div_iff₀ hf (by positivity)).mpr
      rw [mul_comm]
      exact_mod_cast h
    norm_num
    linarith
  · have hq : (S : ℝ)/beta n I ≤ K/(n : ℝ)^3 := by
      apply (div_le_div_iff₀ hf (by positivity)).mpr
      rw [mul_comm]
      exact_mod_cast h
    linarith
/-- The two trivial coarse cut sets each have count one, including coarse size one. -/
theorem sampled_count_one_or_nontrivial {n d : ℕ} {I : Finset ℕ}
    (hI : I ∈ nontrivialCuts n) (hd : d ∈ nonidentityDivisors n) :
    beta (n/d) (scaledCuts d I) = 1 ∨ scaledCuts d I ∈ nontrivialCuts (n/d) := by
  obtain ⟨hdn,_,hd2⟩ := mem_nonidentityDivisors_iff.mp hd
  have hsub : scaledCuts d I ⊆ Finset.Ico 1 (n/d) := by
    rw [scaledCuts_eq_filter (mem_nontrivialCuts_iff.mp hI).1 (by omega) hdn]
    exact Finset.filter_subset _ _
  by_cases he : (scaledCuts d I).Nonempty
  · by_cases hf : scaledCuts d I = Finset.Ico 1 (n/d)
    · exact Or.inl (hf ▸ beta_full _)
    · exact Or.inr (mem_nontrivialCuts_iff.mpr ⟨hsub,he,hf⟩)
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, beta_empty]
    exact Or.inl rfl

#print axioms deep_pointwise_of_comparisons
end KiwiLean.Wave50_8
