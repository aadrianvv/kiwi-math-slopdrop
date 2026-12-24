import KiwiLean.P6b.ExactStarEnvelope
import KiwiLean.P6b.ExactNonstarRemainder
import KiwiLean.P6b.ExactMaximumScores

/-! The two sources of strictness in the normalized upper count. The
nonstar loss is paid in the two-edge term. If there are no disjoint
edges, a missing full-support fan still loses the last positive term. -/
namespace KiwiLean.P6b.Exact

open Finset
noncomputable section

theorem upper_gain_le {d s t n : ℕ} (hdt : d ≤ t)
    (hs : 0 < s) (hsn : s ≤ n) (htn : t ≤ n)
    {A : ℕ → ℝ} (hA : ∀ q < d, A q ≤ starBudget d s t q)
    {P C z : ℝ} (hP : 0 ≤ P) (hlarge : C < n)
    (hgap : 0 < P → 1 < d ∧
      A 1 ≤ starBudget d s t 1 - P/((s:ℝ)*t*((t:ℝ)-1)))
    (hz : z ≤ C*P/(n:ℝ)^4) :
    (∑ q ∈ range d, A q) + z ≤ starGain s t d ∧
     (0 < P → (∑ q ∈ range d, A q) + z < starGain s t d) := by
  by_cases hp : 0 < P
  · obtain ⟨hd,hg⟩ := hgap hp
    have H := exact_star_wins_with_disjoint_pairs hd hdt hs hsn htn hA
      (show 0 < P/2 by positivity) (show 2*C < 2*(n:ℝ) by linarith)
      (by convert hg using 1; ring)
      (by convert hz using 1; ring)
    exact ⟨H.le,fun _ ↦ H⟩
  · have hzero : P = 0 := le_antisymm (le_of_not_gt hp) hP
    have hz' : z ≤ 0 := by simpa [hzero] using hz
    exact ⟨(add_le_of_le_of_nonpos (starTotal_le hdt hA) hz'),fun hh ↦ (hp hh).elim⟩

theorem zero_full_fan_strict {d s t : ℕ} (hd : 0 < d) (hdt : d ≤ t) (hs : 0 < s)
    {A : ℕ → ℝ} (hA : ∀ q < d, A q ≤ starBudget d s t q) (hlast : A (d-1) = 0)
    {z : ℝ} (hz : z ≤ 0) : (∑ q ∈ range d, A q) + z < starGain s t d := by
  have hh : 0 < starBudget d s t (d-1) := by
    unfold starBudget
    rw [Nat.sub_add_cancel hd]
    have h₁ : 0 < d.descFactorial d := Nat.descFactorial_pos.2 (by omega)
    have h₂ : 0 < t.descFactorial d := Nat.descFactorial_pos.2 (by omega)
    positivity
  have hlt : ∑ q ∈ range d, A q < ∑ q ∈ range d, starBudget d s t q := by
    exact sum_lt_sum (fun q hq ↦ hA q (mem_range.mp hq))
      ⟨d-1,mem_range.mpr (by omega),by rwa [hlast]⟩
  have H := missing_star_gain hdt s
  exact ((add_le_of_le_of_nonpos (le_refl _) hz).trans_lt hlt).trans_eq H

#print axioms upper_gain_le
#print axioms zero_full_fan_strict

end
end KiwiLean.P6b.Exact
