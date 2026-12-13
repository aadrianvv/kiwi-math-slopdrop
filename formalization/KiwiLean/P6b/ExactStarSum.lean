import Mathlib

/-! Exact enumeration identity for the missing-edge single-star candidate. -/
namespace KiwiLean.P6b
open Finset
noncomputable section

def fallingRatio : ℕ → ℕ → ℕ → ℝ
  | _, _, 0 => 1
  | a, b, q+1 => (a:ℝ)/b * fallingRatio (a-1) (b-1) q

theorem fallingRatio_desc (a b q : ℕ) (hq : q ≤ b) :
    fallingRatio a b q = (a.descFactorial q:ℝ)/(b.descFactorial q:ℝ) := by
  induction q generalizing a b with
  | zero => simp [fallingRatio]
  | succ q ih =>
    rw [fallingRatio,ih _ _ (by omega)]
    have he (n : ℕ) : n.descFactorial (q+1) = n*(n-1).descFactorial q := by
      cases n with
      | zero => simp
      | succ n => simp only [Nat.succ_descFactorial_succ,Nat.succ_sub_one]
    rw [he a,he b,Nat.cast_mul,Nat.cast_mul]
    rw [← mul_div_mul_comm]

/-- Summing all nonempty prefixes of a prescribed group of omitted
neighbors, normalized by the available neighbor positions. -/
theorem fallingRatio_starSum {d t : ℕ} (h : d ≤ t) :
    ∑ q ∈ range d, fallingRatio d t (q+1) = (d:ℝ)/((t:ℝ)-d+1) := by
  induction d generalizing t with
  | zero => simp
  | succ d ih =>
    have ht : 1 ≤ t := by omega
    have hdt : d ≤ t-1 := by omega
    rw [sum_range_succ']
    have step (q : ℕ) : fallingRatio (d+1) t (q+1) =
        ((d+1:ℕ):ℝ)/t * fallingRatio d (t-1) q := by
      simp only [fallingRatio,Nat.add_sub_cancel]
    have hz : fallingRatio d (t-1) 0 = 1 := rfl
    simp only [step,hz]
    rw [← mul_sum,ih hdt,Nat.cast_sub ht,Nat.cast_succ,Nat.cast_one]
    have htr : (0:ℝ) < t := by exact_mod_cast (show 0<t by omega)
    have hdt' : (d:ℝ)+1 ≤ t := by exact_mod_cast h
    have hne : (t:ℝ)-(d:ℝ) ≠ 0 := by linarith
    rw [show (t:ℝ)-1-(d:ℝ)+1 = (t:ℝ)-d by ring]
    rw [show (t:ℝ)-(d+1:ℝ)+1 = (t:ℝ)-d by ring]
    field_simp [hne,htr.ne']
    ring

theorem missing_star_gain {d t : ℕ} (h : d ≤ t) (s : ℝ) :
    ∑ q ∈ range d, (d.descFactorial (q+1):ℝ)/(s*(t.descFactorial (q+1):ℝ)) =
    (d:ℝ)/(s*((t:ℝ)-d+1)) := by
  calc
    _ = ∑ q ∈ range d, (fallingRatio d t (q+1))/s := by
      apply sum_congr rfl
      intro q hq
      rw [fallingRatio_desc _ _ _ (by have := mem_range.mp hq; omega),div_div,mul_comm s]
    _ = (d:ℝ)/((t:ℝ)-d+1)/s := by rw [← sum_div,fallingRatio_starSum h]
    _ = _ := by rw [div_div,mul_comm s]

#print axioms missing_star_gain
end
end KiwiLean.P6b
