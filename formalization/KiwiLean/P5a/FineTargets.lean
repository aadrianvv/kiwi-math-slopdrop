module

public import KiwiLean.P5a.FineBinsLis
public import KiwiLean.P5a.Occupation
import Mathlib.Tactic.Linarith

/-!
# Predictable fine targets inside an ordered sequence of unit cells
-/

@[expose] public section
namespace KiwiLean.P5a.FineBins

variable {z : ℤ} {M H b : ℕ} {y : ℝ} {l : List ℕ}

/-- Every requested bin fits entirely in its coarse cell. -/
theorem bin_bounds (hM : 0 < M) (hb : b < H*M) (he : bin z H M y = b) :
    (((z + ↑(b/M : ℕ) : ℤ) : ℝ) ≤ (z:ℝ) + (b:ℝ) / M) ∧
    (z:ℝ) + (b:ℝ) / M + 1 / (M:ℝ) ≤ ((z + ↑(b/M : ℕ) : ℤ) : ℝ) + 1 ∧
    (z:ℝ) + (b:ℝ) / M ≤ y ∧ y < (z:ℝ) + (b:ℝ) / M + 1 / (M:ℝ) := by
  have hz : (z:ℝ) ≤ y := by
    by_contra! h
    exact hb.ne (by simpa [bin, h] using he.symm)
  have hm : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  rw [bin, ite_eq_right hz.not_gt] at he
  obtain ⟨hy, hy'⟩ := (Nat.floor_eq_iff (mul_nonneg (sub_nonneg.mpr hz) hm.le)).mp he
  have h₁ : ((b/M : ℕ):ℝ) ≤ (b:ℝ)/M :=
    (le_div_iff₀ hm).mpr (by exact_mod_cast Nat.div_mul_le_self b M)
  have h₂ : ((b:ℝ) + 1) / M ≤ ((b/M : ℕ):ℝ) + 1 := by
    apply (div_le_iff₀ hm).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul hM).mp (Nat.lt_succ_self (b/M))
  rw [add_div] at h₂
  have h₃ := (div_le_iff₀ hm).mpr hy
  have h₄ := (lt_div_iff₀ hm).mpr hy'
  rw [add_div] at h₄
  rw [Int.cast_add, Int.cast_natCast]
  exact ⟨by linarith only [h₁], by linarith only [h₂], by linarith only [h₃],
    by linarith only [h₄]⟩

def schedule (z : ℤ) (M : ℕ) (x : ℕ → ℕ) (l : List ℕ) (t : ℕ) : ℤ :=
  z + ((target x l t / M : ℕ) : ℤ)

theorem isSchedule (z : ℤ) (x : ℕ → ℕ) (hH : 0 < H) (hM : 0 < M)
    (hl : l.Pairwise (· ≤ ·)) (hb : ∀ i ∈ l, i < H*M) :
    IsSchedule z H (schedule z M x l) := by
  constructor
  · intro i j hij
    exact add_le_add_right (Int.ofNat_le.mpr
      (Nat.div_le_div_right (target_mono x hl hij))) _
  · intro t
    have ht := (Nat.div_lt_iff_lt_mul hM).mpr (target_lt x (Nat.mul_pos hH hM) hb t)
    rw [schedule, Finset.mem_Ico]
    exact ⟨le_add_of_nonneg_right (Int.natCast_nonneg _), add_lt_add_right (Int.ofNat_lt.mpr ht) _⟩

end KiwiLean.P5a.FineBins
