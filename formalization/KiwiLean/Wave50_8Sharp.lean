module
public import KiwiLean.Wave50_8SharpAssembly
public import KiwiLean.Wave50_8DeepError
public import KiwiLean.Wave50_8BoundaryPointwise
public import KiwiLean.Wave50_8SampleSharp

/-! Sharp uniform cycle asymptotics and the eventual odd maximum. -/
public section
namespace KiwiLean.Wave50_8
open Wave50_8DivisorLimit Wave50_8SharpEstimates Filter

private theorem sharp_pointwise {n : ℕ} {I : Finset ℕ} (hn : 20 ≤ n)
    (hsize : sharpConstant ≤ n) (hI : I ∈ nontrivialCuts n)
    (hid : (n : ℝ) * betaCycle n I - beta n I =
      ∑ d ∈ nonidentityDivisors n, correction beta n I d) :
    relativeError beta betaCycle n I = 1 / ((n : ℝ)-1) ∨
    relativeError beta betaCycle n I ≤ (if 2 ∣ n then 1 / ((n : ℝ)-3) else 0)
      + ((2*sharpConstant+1152 : ℕ) : ℝ)/(n : ℝ)^2 := by
  rcases interior_cutTurn_or_boundary hn hI with ⟨a,b,ha,hb,hlen,ht⟩ | ⟨D,a,b,hD,_,hs,hw⟩
  · right
    have hlower := beta_block_turn_lower (a := a) (b := b) (c := 1) I (by decide) ht
    have hchoose : (n-1).choose a ≤ beta n I := by
      rw [show n-1 = a+b by omega, show n = a+1+b by omega]
      exact (Nat.le_mul_of_pos_right _ (beta_pos _ _)).trans
        ((Nat.le_mul_of_pos_right _ (beta_pos _ _)).trans hlower)
    have hf := fine_deep_estimate hn ha (by omega) hchoose
    apply (deep_pointwise_of_comparisons (by omega) hf hid ?_).trans
    · push_cast
      gcongr
      linarith
    intro d hd
    rcases sampled_count_one_or_nontrivial hI hd with h | h
    · exact Or.inl h
    obtain ⟨hdn,_,hd2⟩ := mem_nonidentityDivisors_iff.mp hd
    obtain ⟨h2,h3,h4⟩ := sampled_sharp_bounds_of_dvd hsize hd2 hdn (mem_nontrivialCuts_iff.mp hI).1 h
    rcases (show d = 2 ∨ d = 3 ∨ 4 ≤ d by omega) with h | h | h
    · exact Or.inr (Or.inl ⟨h,h2 h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨h,h3 h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h,h4 h⟩))
  · rcases boundary_pointwise hn hsize hI hD hs hw with h | h
    · exact Or.inl h
    · right
      apply h.trans
      push_cast
      gcongr
      linarith [Nat.cast_nonneg (α := ℝ) sharpConstant]

/-- The uniform maximum over all nonempty proper descent sets has leading
constant one; on odd sizes it eventually equals the singleton witness exactly. -/
theorem sharp_uniform_cycle_error :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (1 / ((n : ℝ)-1) ≤ maximumError beta betaCycle n ∧
       maximumError beta betaCycle n ≤ 1 / (n : ℝ) + C/(n : ℝ)^2) ∧
      (Odd n → maximumError beta betaCycle n = 1 / ((n : ℝ)-1)) := by
  let K := 2*sharpConstant+1152
  refine ⟨(K : ℝ)+6, sharp_max_of_pointwise K ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact lower_maximum_at_one hn
  · filter_upwards [eventually_ge_atTop 20, eventually_ge_atTop sharpConstant,
      Wave50_8ExactReindex.signedDivisorIdentity] with n hn hsize hid
    intro I hI
    exact sharp_pointwise hn hsize hI (hid I hI)

#print axioms sharp_uniform_cycle_error
end KiwiLean.Wave50_8
