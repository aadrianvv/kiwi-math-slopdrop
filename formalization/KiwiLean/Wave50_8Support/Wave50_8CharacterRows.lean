module

public import KiwiLean.Wave50_8Support.Wave50_8LowBridge

@[expose] public section

open scoped BigOperators
open Real
namespace KiwiLean.Wave50_8

def correction (n : ℕ) (transpose : Bool) (χ : ℕ → ℝ) : ℝ :=
  ∑ d ∈ correctionDivisors n, rowWeight n transpose d * χ d

/-- Literature interface for Rasala and the character evaluations.
Values are for the untransposed shape; the optional sign twist is
applied by correction itself. -/
inductive CharacterRow (n : ℕ) (f : ℝ) (χ : ℕ → ℝ) : Prop where
  | standard (hf : f = (n:ℝ)-1)
      (hχ : ∀ d ∈ correctionDivisors n, χ d = -1)
  | pair (hf : f = (n:ℝ)*((n:ℝ)-3)/2)
      (hχ : ∀ d ∈ correctionDivisors n, χ d = if d=2 then (n:ℝ)/2 else 0)
  | exterior (hf : f = ((n:ℝ)-1)*((n:ℝ)-2)/2)
      (hχ : ∀ d ∈ correctionDivisors n, χ d = 1 - if d=2 then (n:ℝ)/2 else 0)
  | other (hDegree : (n:ℝ)*((n:ℝ)-1)*((n:ℝ)-5)/6 ≤ f)
      (hχ : ∀ d ∈ n.divisors, 1 < d →
        |χ d| ≤ ((((n/d).factorial:ℝ)*(d:ℝ)^(n/d)) /
          ((n.factorial:ℝ)^(1/(d:ℝ)))) * f^(1/(d:ℝ)))

theorem characterRowEstimate (n : ℕ) (hn : 15 ≤ n) (t : Bool)
    (f : ℝ) (χ : ℕ → ℝ) (h : CharacterRow n f χ) :
    RowEstimate n (exp 1) (correction n t χ/f) := by
  obtain ⟨A,B,C⟩ := normalized_low_rows n (by omega) t
  cases h with
  | standard hf hχ =>
    rw [hf]
    convert A using 2
    exact Finset.sum_congr rfl (fun d hd => congrArg (rowWeight n t d * ·) (hχ d hd))
  | pair hf hχ =>
    rw [hf]
    convert B using 2
    exact Finset.sum_congr rfl (fun d hd => congrArg (rowWeight n t d * ·) (hχ d hd))
  | exterior hf hχ =>
    rw [hf]
    convert C using 2
    exact Finset.sum_congr rfl (fun d hd => congrArg (rowWeight n t d * ·) (hχ d hd))
  | other hD hχ =>
    unfold correction
    rw [Finset.sum_div]
    simp_rw [mul_div_assoc]
    exact rowEstimate_other_of_fomin n hn f hD χ (rowWeight n t)
      (fun d _ => rowWeight_abs_le n t d) hχ

#print axioms characterRowEstimate
end KiwiLean.Wave50_8
