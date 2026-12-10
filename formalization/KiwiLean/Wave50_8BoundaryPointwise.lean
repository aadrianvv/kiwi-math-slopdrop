module

public import KiwiLean.Wave50_8FringeError
public import KiwiLean.Wave50_8TurnCases
public import KiwiLean.Wave50_8SampleSharp
public import KiwiLean.Wave50_8Endpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Relative-error bounds when the fine descent pattern is monotone away from the ends. -/

@[expose] public section
namespace KiwiLean.Wave50_8

open Finset Wave50_8DivisorLimit

theorem relativeError_eq_abs_signedError (n : ℕ) (I : Finset ℕ) :
    relativeError beta betaCycle n I =
      (↑|signedError n I| : ℝ) / (beta n I : ℝ) := by
  have hβ : 0 < (beta n I : ℝ) := by exact_mod_cast beta_pos n I
  rw [relativeError, ← div_self hβ.ne', ← sub_div, abs_div, abs_of_pos hβ]
  simp [signedError]

private theorem endpoint_relativeError_of_count (flip : Bool) {n : ℕ} (hn : 3 ≤ n)
    {D : Finset ℕ} (hD : D ⊆ endpointCuts n) (hcount : beta n D = n-1) :
    relativeError beta betaCycle n (orientedCuts flip n D) = 1 / ((n : ℝ) - 1) := by
  rw [relativeError_eq_abs_signedError, endpoint_error flip hn hD,
    beta_orientedCuts flip n D (hD.trans ((endpointCuts_subset_fringe n).trans (fringeCuts_subset hn))),
    hcount, Int.cast_one, Nat.cast_sub (by omega), Nat.cast_one]

private theorem beta_eq_one_of_trivialCuts {m : ℕ} {D : Finset ℕ} (hD : D ⊆ Ico 1 m)
    (htriv : D ∉ nontrivialCuts m) : beta m D = 1 := by
  by_cases hn : D.Nonempty
  · have hfull : D = Ico 1 m := by
      by_contra he
      exact htriv (mem_nontrivialCuts_iff.mpr ⟨hD, hn, he⟩)
    rw [hfull, beta_full]
  · rw [not_nonempty_iff_eq_empty.mp hn, beta_empty]

/-- Quadratic growth in the fine count and the divisor-two comparison suffice for
the sharp bound on the fine fringe, with no sum over the larger divisors. -/
private theorem fringe_pointwise_of_counts (flip : Bool) {n : ℕ} (hn : 4 ≤ n)
    {D : Finset ℕ} (hD : D ⊆ fringeCuts n)
    (hquad : n^2 ≤ 384 * beta n D)
    (hhalf : 2 ∣ n → scaledCuts 2 D ∈ nontrivialCuts (n/2) →
      (n-3) * beta (n/2) (scaledCuts 2 D) ≤ beta n D) :
    relativeError beta betaCycle n (orientedCuts flip n D) ≤
      (if 2 ∣ n then 1 / ((n : ℝ)-3) else 0) + (1152 : ℝ) / (n : ℝ)^2 := by
  have hβ : 0 < (beta n D : ℝ) := by exact_mod_cast beta_pos n D
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn3 : 0 < (n:ℝ)-3 := by linarith
  have hnsq : 0 < (n:ℝ)^2 := by positivity
  have hquadR : (n:ℝ)^2 ≤ 384 * (beta n D : ℝ) := by exact_mod_cast hquad
  have h3 : 3 / (beta n D : ℝ) ≤ 1152 / (n:ℝ)^2 := by
    apply (div_le_div_iff₀ hβ hnsq).mpr
    linarith
  rw [relativeError_eq_abs_signedError,
    beta_orientedCuts flip n D (hD.trans (fringeCuts_subset (by omega)))]
  rcases Nat.even_or_odd n with he | ho
  · have htwo := even_iff_two_dvd.mp he
    rw [ite_eq_left htwo]
    have habs : (↑|signedError n (orientedCuts flip n D)| : ℝ) ≤
        2 + (beta (n/2) (scaledCuts 2 D) : ℝ) := by
      exact_mod_cast fringe_error_even_le flip (by omega) he hD
    apply (div_le_div_of_nonneg_right habs hβ.le).trans
    by_cases hnontriv : scaledCuts 2 D ∈ nontrivialCuts (n/2)
    · have hh := hhalf htwo hnontriv
      have hhR : ((n:ℝ)-3) * (beta (n/2) (scaledCuts 2 D) : ℝ) ≤ (beta n D : ℝ) := by
        have hcast : ((n-3 : ℕ) : ℝ) = (n:ℝ)-3 := by rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
        rw [← hcast]
        exact_mod_cast hh
      have hhr : (beta (n/2) (scaledCuts 2 D) : ℝ) / (beta n D : ℝ) ≤ 1 / ((n:ℝ)-3) := by
        apply (div_le_div_iff₀ hβ hn3).mpr
        simpa [mul_comm] using hhR
      have h2 := (div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 3) hβ.le).trans h3
      rw [add_div]
      linarith
    · have hsub : scaledCuts 2 D ⊆ Ico 1 (n/2) := by
        rw [scaledCuts_eq_filter (hD.trans (fringeCuts_subset (by omega))) (by decide) htwo]
        exact filter_subset _ _
      rw [beta_eq_one_of_trivialCuts hsub hnontriv, Nat.cast_one]
      rw [show (2 : ℝ) + 1 = 3 by norm_num]
      exact h3.trans (le_add_of_nonneg_left (show 0 ≤ 1 / ((n:ℝ)-3) by positivity))
  · rw [ite_eq_right ho.not_two_dvd_nat, zero_add, fringe_error_odd flip (by omega) ho hD,
      Int.cast_one]
    exact (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 3) hβ.le).trans h3

private theorem exists_orientation_of_boundary {n : ℕ} {D I : Finset ℕ}
    (hI : I ⊆ Ico 1 n) (h : D = I ∨ D = cutComplement n I) :
    ∃ flip, I = orientedCuts flip n D := by
  rcases h with rfl | rfl
  · exact ⟨false, rfl⟩
  · refine ⟨true, ?_⟩
    change I = Ico 1 n \ (Ico 1 n \ I)
    exact (cutComplement_involution hI).symm

/-- Lift the fringe count and divisor-two comparison to the two alternatives for
a fine descent class with no interior turn. -/
private theorem boundary_pointwise_of_counts {n a b : ℕ} (hn : 20 ≤ n) {I D : Finset ℕ}
    (hI : I ∈ nontrivialCuts n) (hD : D = I ∨ D = cutComplement n I)
    (hsub : D ⊆ boundaryEdges n) (hwidth : BoundaryCuts n D a b)
    (hendpoint : ∀ left : Bool, beta n {if left then 1 else n-1} = n-1)
    (hshuffle : (n-2).choose (a+b) ≤ beta n D)
    (hhalf : 2 ∣ n → scaledCuts 2 D ∈ nontrivialCuts (n/2) →
      (n-3) * beta (n/2) (scaledCuts 2 D) ≤ beta n D) :
    relativeError beta betaCycle n I = 1 / ((n : ℝ)-1) ∨
      relativeError beta betaCycle n I ≤
        (if 2 ∣ n then 1 / ((n : ℝ)-3) else 0) + (1152 : ℝ) / (n : ℝ)^2 := by
  obtain ⟨flip, rfl⟩ := exists_orientation_of_boundary (mem_nontrivialCuts_iff.mp hI).1 hD
  have hDf : D ⊆ fringeCuts n := hsub
  by_cases hw : a + b = 1
  · left
    have hsub' := hDf.trans (fringeCuts_subset (by omega))
    rcases boundary_singleton_of_width_one hn hsub' hwidth hw with rfl | rfl
    · apply endpoint_relativeError_of_count flip (by omega)
      · simp [endpointCuts]
      · exact hendpoint true
    · apply endpoint_relativeError_of_count flip (by omega)
      · simp [endpointCuts]
      · exact hendpoint false
  · right
    have hk : 2 ≤ a+b := by have := hwidth.width_pos; omega
    have hk' : a+b ≤ 4 := by have := hwidth.left_le; have := hwidth.right_le; omega
    have hpow : n ^ (a+b) ≤ 384 * beta n D :=
      (Wave50_8SharpEstimates.fringe_choose_lower hn hk hk').trans (Nat.mul_le_mul_left _ hshuffle)
    apply fringe_pointwise_of_counts flip (by omega) hDf _ hhalf
    exact (Nat.pow_le_pow_right (by omega) hk).trans hpow

/-- The unconditional sharp pointwise alternatives for fine boundary orientations. -/
theorem boundary_pointwise {n a b : ℕ} (hn : 20 ≤ n)
    (hsize : Wave50_8SharpEstimates.sharpConstant ≤ n) {I D : Finset ℕ}
    (hI : I ∈ nontrivialCuts n) (hD : D = I ∨ D = cutComplement n I)
    (hsub : D ⊆ boundaryEdges n) (hwidth : BoundaryCuts n D a b) :
    relativeError beta betaCycle n I = 1 / ((n : ℝ)-1) ∨
      relativeError beta betaCycle n I ≤
        (if 2 ∣ n then 1 / ((n : ℝ)-3) else 0) + (1152 : ℝ) / (n : ℝ)^2 := by
  apply boundary_pointwise_of_counts hn hI hD hsub hwidth (beta_endpoint (by omega))
  · have hscale : scaledCuts 1 D = D := by
      ext j
      rw [mem_scaledCuts_iff (by decide), one_mul]
    have hwidth' : a + b + 3 ≤ n := by have := hwidth.left_le; have := hwidth.right_le; omega
    have h := beta_fringe_shuffle_lower (m := n) (a := a) (b := b) (d := 1) (I := D)
      (by decide) hwidth' (by rw [hscale]; exact hwidth.middle_asc)
      (by rw [hscale]; exact hwidth.left_cut) (by rw [hscale]; exact hwidth.right_cut)
    simpa only [one_mul, mul_one] using h
  · intro htwo hnontriv
    exact (sampled_sharp_bounds_of_dvd hsize (by decide) htwo
      (hsub.trans (fringeCuts_subset (by omega))) hnontriv).1 rfl

/-- The single cut at position one attains the sharp lower bound. -/
theorem endpoint_one_relativeError {n : ℕ} (hn : 3 ≤ n) :
    relativeError beta betaCycle n {1} = 1 / ((n : ℝ)-1) :=
  endpoint_relativeError_of_count false hn (by simp [endpointCuts]) (beta_endpoint (by omega) true)

/-- The maximum is at least the relative error at the single cut at position one. -/
theorem lower_maximum_at_one {n : ℕ} (hn : 3 ≤ n) :
    1 / ((n : ℝ)-1) ≤ maximumError beta betaCycle n := by
  have hmem : ({1} : Finset ℕ) ∈ nontrivialCuts n := by
    refine mem_nontrivialCuts_iff.mpr ⟨?_, by simp, ?_⟩
    · intro i hi
      rw [mem_singleton.mp hi]
      exact mem_Ico.mpr (by omega)
    · intro he
      have htwo : 2 ∈ Ico 1 n := mem_Ico.mpr (by omega)
      rw [← he] at htwo
      simp at htwo
  have hnemp : (nontrivialCuts n).Nonempty := ⟨_, hmem⟩
  rw [maximumError, dite_eq_left hnemp, ← endpoint_one_relativeError hn]
  exact Finset.le_sup' (relativeError beta betaCycle n) hmem

#print axioms relativeError_eq_abs_signedError
#print axioms boundary_pointwise
#print axioms endpoint_one_relativeError
#print axioms lower_maximum_at_one

end KiwiLean.Wave50_8
