import KiwiLean.R552.BernoulliLogConcavity
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # A supporting line to the log-mass at an interior index -/

set_option autoImplicit false

open Set Finset
open scoped BigOperators Classical
noncomputable section
namespace KiwiLean.R552

private theorem finite_differences_antitone (L : ℕ → ℝ) (M : ℕ)
    (h : ∀ i, i+2 ≤ M → L (i+2)-L (i+1) ≤ L (i+1)-L i)
    {i j : ℕ} (hij : i ≤ j) (hj : j+1 ≤ M) :
    L (j+1)-L j ≤ L (i+1)-L i := by
  induction j with
  | zero =>
    have he : i=0 := by omega
    subst i
    exact le_rfl
  | succ j ih =>
    by_cases he : i=j+1
    · subst i; exact le_rfl
    · exact (h j (by omega)).trans (ih (by omega) (by omega))

private theorem finite_differences_lower (L : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j) {b : ℝ}
    (h : ∀ k, i ≤ k → k < j → b ≤ L (k+1)-L k) :
    ((j:ℝ)-(i:ℝ))*b ≤ L j-L i := by
  induction j with
  | zero =>
    have he : i=0 := by omega
    subst i
    simp
  | succ j ih =>
    by_cases he : i=j+1
    · subst i; simp
    · have hJ : i ≤ j := by omega
      have hI := ih hJ (fun k hki hk => h k hki (by omega))
      have hLast := h j hJ (by omega)
      push_cast
      linarith only [hI,hLast]

theorem supporting_line_of_logConcave (p : ℕ → ℝ) {M k : ℕ}
    (hk : 0 < k) (hkM : k ≤ M)
    (hp : ∀ i ≤ M, 0 < p i)
    (hlc : ∀ i, i+2 ≤ M → p i * p (i+2) ≤ (p (i+1))^2) :
    ∃ b : ℝ, ∀ j ≤ M, Real.log (p j) ≤ Real.log (p k) + b*((j:ℝ)-(k:ℝ)) := by
  let L (i : ℕ) := Real.log (p i)
  have h (i : ℕ) (hi : i+2 ≤ M) : L (i+2)-L (i+1) ≤ L (i+1)-L i := by
    have H := Real.log_le_log (mul_pos (hp i (by omega)) (hp (i+2) hi)) (hlc i hi)
    rw [Real.log_mul (hp i (by omega)).ne' (hp (i+2) hi).ne',Real.log_pow] at H
    dsimp [L]
    norm_num at H
    linarith only [H]
  let b := L k - L (k-1)
  have hLeft (j : ℕ) (hj : j < k) : b ≤ L (j+1)-L j := by
    have H := finite_differences_antitone L M h (show j≤k-1 by omega)
      (show k-1+1≤M by omega)
    rw [show k-1+1=k by omega] at H
    exact H
  have hRight (j : ℕ) (hj : k ≤ j) (hjM : j < M) : L (j+1)-L j ≤ b := by
    have H := finite_differences_antitone L M h (show k-1≤j by omega)
      (show j+1≤M by omega)
    rw [show k-1+1=k by omega] at H
    exact H
  refine ⟨b,fun j hj => ?_⟩
  change L j ≤ L k+b*((j:ℝ)-(k:ℝ))
  rcases le_total j k with hj' | hj'
  · have H := finite_differences_lower L hj' (fun l _ hl => hLeft l hl)
    linarith only [H]
  · have H := finite_differences_lower (fun l => -L l) hj' (b := -b)
      (fun l hl hlt => by linarith only [hRight l hl (by omega)])
    linarith only [H]

theorem central_log_le_weighted_sum (p : ℕ → ℝ) {M k : ℕ}
    (hk : 0 < k) (hkM : k ≤ M)
    (hp : ∀ i ≤ M, 0 < p i)
    (hlc : ∀ i, i+2 ≤ M → p i * p (i+2) ≤ (p (i+1))^2)
    (hMass : ∑ i ∈ Finset.range (M+1), p i = 1)
    (hMean : ∑ i ∈ Finset.range (M+1), p i*(i:ℝ) = k) :
    (∑ i ∈ Finset.range (M+1), p i*Real.log (p i)) ≤ Real.log (p k) := by
  obtain ⟨b,hb⟩ := supporting_line_of_logConcave p hk hkM hp hlc
  calc
    _ ≤ ∑ i ∈ Finset.range (M+1), p i*(Real.log (p k)+b*((i:ℝ)-k)) :=
      Finset.sum_le_sum fun i hi => by
        have hI := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact mul_le_mul_of_nonneg_left (hb i hI) (hp i hI).le
    _ = _ := by
      have h : ∑ i ∈ Finset.range (M+1), p i*(Real.log (p k)+b*((i:ℝ)-k)) =
          Real.log (p k)*(∑ i ∈ Finset.range (M+1), p i) +
            b*((∑ i ∈ Finset.range (M+1), p i*(i:ℝ)) - (∑ i ∈ Finset.range (M+1), p i)*(k:ℝ)) := by
        simp only [Finset.mul_sum,Finset.sum_mul,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h,hMass,hMean]
      ring

end KiwiLean.R552
