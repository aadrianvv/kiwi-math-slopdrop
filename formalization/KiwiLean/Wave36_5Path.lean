import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Interval
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Lift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Wave 36.5. Spectrum at the bottom of the one-label weighted path on
0,...,N. Integer indexing allows differences at the endpoints; their
outward coefficients vanish. The interchange walk on permutations requires
a separate argument. -/

namespace KiwiLean.Wave36_5Path

def weight (N x : ℤ) : ℝ := ((x : ℝ) + 1) * ((N : ℝ) - x)

def slope (f : ℤ → ℝ) (x : ℤ) := f (x+1) - f x

def laplacian (N : ℤ) (f : ℤ → ℝ) (x : ℤ) :=
  weight N (x-1) * slope f (x-1) - weight N x * slope f x

def IsEigen (N : ℤ) (f : ℤ → ℝ) (eigenvalue : ℝ) :=
  ∀ x, 0 ≤ x → x ≤ N → laplacian N f x = eigenvalue * f x

private theorem slope_eq {N : ℤ} {f : ℤ → ℝ} {eigenvalue : ℝ} (h : IsEigen N f eigenvalue)
    (x : ℤ) (hx : 0 ≤ x) (hxN : x < N) :
    (eigenvalue - 2) * slope f x =
      weight N (x-1) * (slope f x - slope f (x-1)) +
      weight N (x+1) * (slope f x - slope f (x+1)) := by
  have e := h x hx hxN.le
  have e' := h (x+1) (by omega) (by omega)
  have hw : 2 * weight N x - weight N (x-1) - weight N (x+1) = 2 := by
    simp [weight]; ring
  unfold laplacian at e e'
  rw [show x+1-1=x by omega] at e'
  have ed : eigenvalue * slope f x = eigenvalue * f (x+1) - eigenvalue * f x := by rw [slope, mul_sub]
  rw [sub_mul, ed, ← e', ← e]
  linear_combination slope f x * hw

/-- Every eigenfunction with a nonzero slope on the path has eigenvalue at least 2. -/
theorem eigenvalue_ge_two {N : ℤ} {f : ℤ → ℝ} {eigenvalue : ℝ} (h : IsEigen N f eigenvalue)
    (nonconstant : ∃ k, 0 ≤ k ∧ k < N ∧ slope f k ≠ 0) : 2 ≤ eigenvalue := by
  obtain ⟨k,hk,hkN,hk'⟩ := nonconstant
  let edges := Finset.Ico (0 : ℤ) N
  have kne : k ∈ edges := Finset.mem_Ico.mpr ⟨hk,hkN⟩
  obtain ⟨x, hx, hmax⟩ := edges.exists_max_image (fun i => |slope f i|) ⟨k,kne⟩
  obtain ⟨hx0,hxN⟩ := Finset.mem_Ico.mp hx
  have hn : 0 < |slope f x| := lt_of_lt_of_le (abs_pos.mpr hk') (hmax k kne)
  have flank (j : ℤ) (hj : j ∈ edges) : 0 ≤ (slope f x - slope f j) * slope f x := by
    have hj' := abs_le.mp (hmax j hj)
    rcases le_total 0 (slope f x) with hp | hp
    · rw [abs_of_nonneg hp] at hj'
      exact mul_nonneg (sub_nonneg.mpr hj'.2) hp
    · rw [abs_of_nonpos hp] at hj'
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hj'.1]) hp
  have guard (j : ℤ) (hj : 0 ≤ j) (hjN : j < N) :
      0 ≤ weight N j * ((slope f x - slope f j) * slope f x) := by
    apply mul_nonneg _ (flank j (Finset.mem_Ico.mpr ⟨hj,hjN⟩))
    unfold weight
    have h₁ : (0:ℝ) ≤ j := by exact_mod_cast hj
    have h₂ : (j:ℝ) ≤ N := by exact_mod_cast hjN.le
    exact mul_nonneg (by linarith) (by linarith)
  have left : 0 ≤ weight N (x-1) * ((slope f x - slope f (x-1)) * slope f x) := by
    by_cases e : x = 0
    · simp [e, weight]
    · exact guard _ (by omega) (by omega)
  have right : 0 ≤ weight N (x+1) * ((slope f x - slope f (x+1)) * slope f x) := by
    by_cases e : x+1 = N
    · simp [e, weight]
    · exact guard _ (by omega) (by omega)
  have eqn := congrArg (· * slope f x) (slope_eq h x hx0 hxN)
  simp only [add_mul, mul_assoc] at eqn
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left (eqn.symm ▸ add_nonneg left right)
    (mul_self_pos.mpr (abs_pos.mp hn)))

/-- The centered coordinate supplies the gap eigenfunction, with slope one. -/
theorem centered_coordinate (N : ℤ) :
    IsEigen N (fun x => (x : ℝ) - N / 2) 2 := by
  intro x _ _
  simp [laplacian, weight, slope]
  ring

/-- All two-eigenfunctions are affine, including both endpoints of the path. -/
theorem gap_eigenspace {N : ℤ} (hN : 0 < N) {f : ℤ → ℝ} (h : IsEigen N f 2) :
    ∃ c : ℝ, ∀ x, 0 ≤ x → x ≤ N → f x = c * ((x : ℝ) - N/2) := by
  let c := slope f 0
  have constantSlope (k : ℕ) (hk : (k : ℤ) < N) : slope f k = c := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => rfl
      | succ k =>
        have hk' : (k : ℤ) < N := by omega
        have he := slope_eq h (k : ℤ) (by omega) hk'
        have prev : weight N ((k : ℤ)-1) * (slope f k - slope f ((k : ℤ)-1)) = 0 := by
          cases k with
          | zero => simp [weight]
          | succ k =>
            simp only [Nat.cast_succ, add_sub_cancel_right]
            rw [show slope f ((k : ℤ)+1) = c from ih (k+1) (by omega) (by omega),
              ih k (by omega) (by omega)]
            simp
        rw [prev] at he
        have hp : 0 < weight N ((k : ℤ)+1) := by
          unfold weight
          push_cast
          have : (k : ℝ)+1 < N := by exact_mod_cast hk
          positivity
        have hh : slope f k = slope f ((k : ℤ)+1) := by
          apply sub_eq_zero.mp
          apply (mul_eq_zero.mp (_ : weight N ((k : ℤ)+1) * _ = 0)).resolve_left hp.ne'
          linarith
        exact hh.symm.trans (ih k (by omega) hk')
  have fzero := h 0 (by omega) hN.le
  simp [laplacian, weight] at fzero
  refine ⟨c, ?_⟩
  intro x hx hxN
  lift x to ℕ using hx
  induction x with
  | zero =>
    simp only [Nat.cast_zero, Int.cast_zero, zero_sub, c]
    linarith [fzero]
  | succ x ih =>
    have hs := constantSlope x (by omega)
    unfold slope at hs
    push_cast
    rw [ih (by omega)] at hs
    push_cast at hs
    linarith

#print axioms eigenvalue_ge_two
#print axioms centered_coordinate
#print axioms gap_eigenspace

end KiwiLean.Wave36_5Path
