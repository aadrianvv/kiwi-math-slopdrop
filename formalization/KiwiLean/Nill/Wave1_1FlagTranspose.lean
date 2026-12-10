import KiwiLean.Nill.Wave1_1FlagBudget

open scoped BigOperators
namespace KiwiLean.Wave1_1
variable {F : Type*} [Fintype F] [DecidableEq F]

/-- Count chains upward by applying the transpose of the descending
walk operator. The initial unit mass is fixed at the top polytope. -/
noncomputable def upwardCount (pred : F → Finset F) (top : F) : ℕ → F → ℝ
  | 0, x => if x = top then 1 else 0
  | k+1, x => ∑ y, if x ∈ pred y then upwardCount pred top k y else 0

theorem upwardCount_nonneg (pred : F → Finset F) (top : F) (k : ℕ) (x : F) :
    0 ≤ upwardCount pred top k x := by
  induction k generalizing x with
  | zero => simp only [upwardCount]; split <;> norm_num
  | succ k ih =>
    apply Finset.sum_nonneg
    intro y _
    split <;> simp [ih]

theorem flag_weight_transpose (pred : F → Finset F) (v : F → ℝ)
    (top : F) (k : ℕ) :
    (∑ x, upwardCount pred top k x * v x) = chainVolume pred v k top := by
  induction k generalizing v with
  | zero => simp [upwardCount,chainVolume,ite_mul]
  | succ k ih =>
    let u (f : F) := ∑ g ∈ pred f, v g
    have h (n : ℕ) (f : F) : chainVolume pred u n f = chainVolume pred v (n+1) f := by
      induction n generalizing f with
      | zero => rfl
      | succ n hi => simp only [chainVolume,hi]
    calc
      _ = ∑ x, ∑ y, if x ∈ pred y then upwardCount pred top k y * v x else 0 := by
        simp only [upwardCount,Finset.sum_mul,ite_mul,zero_mul]
      _ = ∑ y, ∑ x, if x ∈ pred y then upwardCount pred top k y * v x else 0 := Finset.sum_comm
      _ = ∑ y, upwardCount pred top k y * u y := by
        apply Finset.sum_congr rfl
        intro y _
        rw [← Finset.sum_filter]
        simp [u,Finset.mul_sum]
      _ = chainVolume pred v (k+1) top := (ih u).trans (h k top)

theorem upwardCount_supported (pred : F → Finset F) (rank : F → ℕ)
    (h : ∀ x y, y ∈ pred x → rank y = rank x+1) (top : F)
    (k : ℕ) (x : F) (hn : rank x ≠ rank top+k) :
    upwardCount pred top k x = 0 := by
  induction k generalizing x with
  | zero =>
    have hx : x ≠ top := by rintro rfl; exact hn (by simp)
    simp [upwardCount,hx]
  | succ k ih =>
    unfold upwardCount
    apply Finset.sum_eq_zero
    intro y _
    split
    · rename_i hp
      exact ih y (by have H := h y x hp; omega)
    · rfl

#print axioms flag_weight_transpose
#print axioms upwardCount_supported
end KiwiLean.Wave1_1
