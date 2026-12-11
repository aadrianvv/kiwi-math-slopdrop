import KiwiLean.PermutationCompression.Wave42_6Overlap
import Mathlib.Data.Nat.Factorial.Cast

namespace KiwiLean.Wave42_6
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def permMean (f : Equiv.Perm α → ℝ) : ℝ :=
  (∑ p : Equiv.Perm α, f p) / Fintype.card (Equiv.Perm α)

noncomputable def oneOverlapProb (s : Finset α) : ℝ :=
  permMean (fun p => if (overlap s p).card = 1 then 1 else 0)

theorem oneOverlapProb_lower (s : Finset α) :
    (s.card : ℝ)^2 / Fintype.card α -
      ((s.card : ℝ)*((s.card : ℝ)-1))^2 /
        ((Fintype.card α : ℝ)*((Fintype.card α : ℝ)-1)) ≤ oneOverlapProb s := by
  have E1 := overlap_falling_moment 1 s
  simp only [Nat.descFactorial_one] at E1
  have E2 := overlap_falling_moment 2 s
  simp only [Nat.cast_descFactorial_two] at E2
  rw [← E1,← E2,← sub_div,← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum (fun p _ => one_overlap_minorant (overlap s p).card)

theorem oneOverlapProb_sparse (s : Finset α) (hd : 2 ≤ Fintype.card α)
    (hlo : (Fintype.card α : ℝ)/16 ≤ (s.card : ℝ)^2)
    (hhi : (s.card : ℝ)^2 ≤ (Fintype.card α : ℝ)/4) :
    (1 : ℝ)/32 ≤ oneOverlapProb s := by
  let d : ℝ := Fintype.card α
  let q : ℝ := s.card
  have hD : 2 ≤ d := by dsimp [d]; exact_mod_cast hd
  have hd0 : 0 < d := by positivity
  have hd1 : 0 < d-1 := by linarith
  have hq : 1 ≤ q := by
    have H : 0<s.card := by
      by_contra! h
      have E : s.card = 0 := by omega
      rw [E,Nat.cast_zero,zero_pow (by decide : (2 : ℕ) ≠ 0)] at hlo
      change d/16 ≤ 0 at hlo
      linarith
    dsimp [q]
    exact_mod_cast (show 1 ≤ s.card by omega)
  have Hq : (q-1)^2 ≤ (d-1)/2 := by
    change q^2 ≤ d/4 at hhi
    nlinarith
  have Hr : (q-1)^2/(d-1) ≤ 1/2 := (div_le_iff₀ hd1).mpr (by linarith)
  have Hh : (1:ℝ)/16 ≤ q^2/d := (le_div_iff₀ hd0).mpr (by
    change d/16 ≤ q^2 at hlo
    simpa [div_eq_mul_inv,mul_comm] using hlo)
  have Hw := oneOverlapProb_lower s
  change q^2/d - (q*(q-1))^2/(d*(d-1)) ≤ _ at Hw
  have E : (q*(q-1))^2/(d*(d-1)) = (q^2/d)*((q-1)^2/(d-1)) := by
    rw [mul_pow,mul_div_mul_comm]
  rw [E] at Hw
  have Hmul := mul_le_mul_of_nonneg_left Hr (show 0≤q^2/d by positivity)
  linarith

#print axioms oneOverlapProb_lower
#print axioms oneOverlapProb_sparse
end KiwiLean.Wave42_6
