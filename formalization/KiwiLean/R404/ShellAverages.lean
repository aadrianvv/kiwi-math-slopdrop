import KiwiLean.R404.GridDifferences
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Tactic

/-! FISHER §5: forward averaging yields a polynomially suppressed local
bound even for a nonmonotone shell mass. Positivity is used only when
bounding the average by the tail mass. -/

open Finset

namespace KiwiLean.R404

noncomputable section

def forwardAverage (H : ℕ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ range H, f (n+i)) / (H : ℝ)

def iterAverage (H : ℕ) : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, f => f
  | k+1, f => forwardAverage H (iterAverage H k f)

def stepDiff (H : ℕ) : ℕ → (ℕ → ℝ) → (ℕ → ℝ)
  | 0, f => f
  | j+1, f => fun n => stepDiff H j f (n+H) - stepDiff H j f n

theorem stepDiff_one (j : ℕ) (f : ℕ → ℝ) (n : ℕ) :
    stepDiff 1 j f n = diff j f n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih => simp only [stepDiff, diff, ih]

theorem diff_forwardAverage (H j : ℕ) (f : ℕ → ℝ) (n : ℕ) :
    diff j (forwardAverage H f) n = forwardAverage H (diff j f) n := by
  induction j generalizing n with
  | zero => rfl
  | succ j ih =>
    rw [diff, ih, ih]
    unfold forwardAverage
    rw [← sub_div, ← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [diff, show n+1+i = n+i+1 by omega]

theorem diff_iterAverage (H k j : ℕ) (f : ℕ → ℝ) (n : ℕ) :
    diff j (iterAverage H k f) n = iterAverage H k (diff j f) n := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [iterAverage, diff_forwardAverage, funext ih]

private theorem forwardAverage_succ_sub (H : ℕ) (f : ℕ → ℝ) (n : ℕ) :
    forwardAverage H f (n+1) - forwardAverage H f n = (f (n+H) - f n) / (H : ℝ) := by
  unfold forwardAverage
  rw [← sub_div]
  congr 1
  induction H with
  | zero => simp
  | succ H ih =>
    simp only [sum_range_succ] at *
    rw [show n+1+H = n+H+1 by omega, ← Nat.add_assoc]
    linarith

theorem diff_iterAverage_cancel (H j : ℕ) (f : ℕ → ℝ) (n : ℕ) :
    diff j (iterAverage H j f) n = stepDiff H j f n / (H : ℝ) ^ j := by
  induction j generalizing n with
  | zero => simp [iterAverage, diff, stepDiff]
  | succ j ih =>
    rw [diff, iterAverage, diff_forwardAverage, diff_forwardAverage,
      forwardAverage_succ_sub, ih, ih, stepDiff, ← sub_div, div_div, pow_succ]

private theorem iterAverage_swap (H k : ℕ) (f : ℕ → ℝ) :
    iterAverage H (k+1) f = iterAverage H k (forwardAverage H f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change forwardAverage H (iterAverage H (k+1) f) =
      forwardAverage H (iterAverage H k (forwardAverage H f))
    rw [ih]

/-- Difference of order j of a (j+1)-times averaged sequence: exactly j
shift-H differences of the last average, divided by H^j. -/
theorem diff_iterAverage_succ (H j : ℕ) (f : ℕ → ℝ) (n : ℕ) :
    diff j (iterAverage H (j+1) f) n =
      stepDiff H j (forwardAverage H f) n / (H : ℝ) ^ j := by
  rw [iterAverage_swap, diff_iterAverage_cancel]

theorem stepDiff_le_of_bound (H j : ℕ) {f : ℕ → ℝ} {n : ℕ} {B : ℝ}
    (hf : ∀ l ≥ n, |f l| ≤ B) :
    ∀ l ≥ n, |stepDiff H j f l| ≤ (2 : ℝ) ^ j * B := by
  induction j with
  | zero => simpa [stepDiff] using hf
  | succ j ih =>
    intro l hl
    have hlH : n ≤ l + H := by omega
    rw [stepDiff, pow_succ]
    exact (abs_sub _ _).trans (by linarith [ih l hl, ih (l+H) hlH])

private theorem abs_shift_le_of_next_diff {f : ℕ → ℝ} {n : ℕ} {B : ℝ}
    (hf : ∀ l ≥ n, |f (l+1) - f l| ≤ B) (l : ℕ) (hl : n ≤ l) (i : ℕ) :
    |f (l+i) - f l| ≤ (i : ℝ) * B := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := hf (l+i) (by omega)
    rw [Nat.cast_succ, add_mul, one_mul, ← Nat.add_assoc]
    exact (abs_sub_le (f (l+i+1)) (f (l+i)) (f l)).trans (by linarith)

private theorem abs_forwardAverage_sub_le {H : ℕ} (hH : 0 < H) (f : ℕ → ℝ) (n : ℕ) (z : ℝ) :
    |forwardAverage H f n - z| ≤ (∑ i ∈ range H, |f (n+i) - z|) / (H : ℝ) := by
  have hp : (0 : ℝ) < H := by exact_mod_cast hH
  have e : forwardAverage H f n - z = (∑ i ∈ range H, (f (n+i) - z)) / (H : ℝ) := by
    unfold forwardAverage
    rw [sum_sub_distrib]
    simp only [sum_const, card_range, nsmul_eq_mul]
    field_simp
  rw [e, abs_div, abs_of_nonneg hp.le]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) hp.le

/-- Error of k averages on a sequence whose next forward difference
is bounded. All shifts stay at or to the right of n. -/
theorem iterAverage_error {H : ℕ} (hH : 0 < H) (k : ℕ)
    {f : ℕ → ℝ} {n : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ l ≥ n, |f (l+1) - f l| ≤ B) :
    ∀ l ≥ n, |iterAverage H k f l - f l| ≤ (k : ℝ) * (H : ℝ) * B := by
  have hp : (0 : ℝ) < H := by exact_mod_cast hH
  induction k with
  | zero => simp [iterAverage]
  | succ k ih =>
    intro l hl
    rw [iterAverage]
    refine (abs_forwardAverage_sub_le hH _ _ _).trans ?_
    apply (div_le_iff₀ hp).mpr
    calc
      _ ≤ ∑ _i ∈ range H, ((k+1 : ℕ) : ℝ) * (H : ℝ) * B := by
        apply sum_le_sum
        intro i hi
        have h := ih (l+i) (by omega)
        have g := abs_shift_le_of_next_diff hf l hl i
        have ic : (i : ℝ) ≤ H := by exact_mod_cast (mem_range.mp hi).le
        refine (abs_sub_le _ _ _).trans ((add_le_add h g).trans ?_)
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right ic hB]
      _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring

/-- A direct forward-averaging interpolation for nonnegative masses.
The only tail hypothesis is on finite intervals, so this applies to
both finitely and infinitely supported lattice masses. -/
theorem finite_average_suppression {p : ℕ → ℝ} {H n : ℕ} (hH : 0 < H) (j : ℕ)
    (hp : ∀ l, 0 ≤ p l) {T B : ℝ} (hB : 0 ≤ B)
    (tail : ∀ l ≥ n, ∀ L, (∑ i ∈ range L, p (l+i)) ≤ T)
    (higher : ∀ l ≥ n, |diff (j+1) p l| ≤ B) :
    |diff j p n| ≤ (2 : ℝ) ^ j * T / (H : ℝ) ^ (j+1) +
      ((j+1 : ℕ) : ℝ) * (H : ℝ) * B := by
  have hpH : (0 : ℝ) < H := by exact_mod_cast hH
  have hA (l : ℕ) (hl : n ≤ l) : |forwardAverage H p l| ≤ T / (H : ℝ) := by
    have hsum : 0 ≤ ∑ i ∈ range H, p (l+i) := sum_nonneg fun _ _ => hp _
    rw [forwardAverage, abs_of_nonneg (div_nonneg hsum hpH.le)]
    exact div_le_div_of_nonneg_right (tail l hl H) hpH.le
  let v := diff j (iterAverage H (j+1) p) n
  have hv : |v| ≤ 2 ^ j * T / (H : ℝ) ^ (j+1) := by
    unfold v
    rw [diff_iterAverage_succ, abs_div, abs_of_nonneg (by positivity : 0 ≤ (H : ℝ) ^ j)]
    calc
      _ ≤ ((2 : ℝ) ^ j * (T / (H : ℝ))) / (H : ℝ) ^ j :=
        div_le_div_of_nonneg_right (stepDiff_le_of_bound H j hA n le_rfl) (by positivity)
      _ = _ := by rw [pow_succ]; field_simp
  have he : |v - diff j p n| ≤ ((j+1 : ℕ) : ℝ) * (H : ℝ) * B := by
    unfold v
    rw [diff_iterAverage]
    exact iterAverage_error hH (j+1) hB higher n le_rfl
  calc
    |diff j p n| = |v - (v - diff j p n)| := by rw [sub_sub_cancel]
    _ ≤ |v| + |v - diff j p n| := abs_sub _ _
    _ ≤ _ := add_le_add hv he

#print axioms finite_average_suppression

end
end KiwiLean.R404
