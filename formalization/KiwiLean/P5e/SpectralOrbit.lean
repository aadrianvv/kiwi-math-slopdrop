import KiwiLean.P5e.SpectralSums
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Abel

/-! Compactness is needed only for a one-step delayed, normalized
orbit. The positive mass functional need not control the whole cone. -/
namespace KiwiLean.P5e.Cone.Mellin
open Finset Set
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def weighted (u : ℕ → E) (s : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (s^i)⁻¹ • u (i+1)

def normed (u : ℕ → E) (a : ℕ → ℝ) (s : ℝ) (n : ℕ) :=
  (mass a s n)⁻¹ • weighted u s n

variable {u : ℕ → E} {a : ℕ → ℝ} {s : ℝ} {n : ℕ}

theorem normed_mem {S : Set E} (hS : Convex ℝ S) (h : ∀ i, (a i)⁻¹ • u (i+1) ∈ S)
    (ha : ∀ i, 0 < a i) (hs : 0 < s) (hm : 0 < mass a s n) :
    normed u a s n ∈ S := by
  let w := fun i : ℕ ↦ (a i/s^i)/mass a s n
  have hw : ∑ i ∈ Finset.range n, w i = 1 := by
    unfold w
    rw [← Finset.sum_div]
    exact div_self hm.ne'
  have he (i : ℕ) : w i • ((a i)⁻¹ • u (i+1)) =
      (mass a s n)⁻¹ • ((s^i)⁻¹ • u (i+1)) := by
    have hh := ha i
    rw [smul_smul,smul_smul]
    congr 1
    unfold w
    field_simp
  have hu := hS.sum_mem (w := w) (z := fun i ↦ (a i)⁻¹ • u (i+1))
    (fun i _ ↦ div_nonneg (div_nonneg (ha i).le (by positivity)) hm.le) hw (fun i _ ↦ h i)
  simpa only [he,← Finset.smul_sum,normed,weighted] using hu

theorem telescope (u : ℕ → E) (hs : 0 < s) (n : ℕ) :
    weighted (fun i ↦ u (i+1)) s n - s • weighted u s n =
      s • ((s^n)⁻¹ • u (n+1) - u 1) := by
  have h (u : ℕ → E) (k : ℕ) : weighted u s (k+1) =
      weighted u s k + (s^k)⁻¹ • u (k+1) := by
    unfold weighted
    rw [sum_range_succ]
  induction n with
  | zero => simp [weighted]
  | succ n ih =>
    rw [h,h,smul_add,add_sub_add_comm,ih]
    rw [smul_sub,smul_sub,show s • ((s^(n+1))⁻¹ • u (n+1+1)) =
        (s^n)⁻¹ • u (n+1+1) by rw [smul_smul,pow_succ,mul_inv,
          mul_left_comm,mul_inv_cancel₀ hs.ne',mul_one]]
    abel

theorem scale_error {D : E →L[ℝ] E} (hu : ∀ i, D (u i) = u (i+1))
    (hs : 0 < s) (a : ℕ → ℝ) (n : ℕ) :
    D (normed u a s n) - s • normed u a s n =
      (mass a s n)⁻¹ • (s • ((s^n)⁻¹ • u (n+1) - u 1)) := by
  have hh : D (weighted u s n) = weighted (fun i ↦ u (i+1)) s n := by
    simp only [weighted,map_sum,map_smul,hu]
  rw [normed,map_smul,hh,smul_comm s (mass a s n)⁻¹,← smul_sub,telescope u hs]

theorem mass_error {L : E →L[ℝ] ℝ} (hu : ∀ i, L (u i) = a i)
    (hs : 0 < s) (hm : 0 < mass a s n) :
    L (normed u a s n) - s = s * (a n/s^n - a 0) / mass a s n := by
  have hh : L (weighted u s n) = s * mass a s (n+1) - s * a 0 := by
    rw [weighted,map_sum,mass,sum_range_succ',mul_add,mul_sum]
    simp only [pow_zero,div_one,add_sub_cancel_right]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    rw [map_smul,hu,smul_eq_mul,pow_succ]
    field_simp
  rw [normed,map_smul,smul_eq_mul,hh,mass_step]
  field_simp
  ring

#print axioms scale_error
#print axioms mass_error
end
end KiwiLean.P5e.Cone.Mellin
