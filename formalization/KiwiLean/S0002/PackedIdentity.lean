import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Kernel-friendly packing lemma. A single exact integer equality at base B
proves a bounded-degree coefficient table is zero, provided every digit is
smaller in absolute value than B. Does not use native_decide. -/
namespace KiwiLean.S0002.PackedIdentity

def eval (B : ℤ) : List ℤ → ℤ
  | [] => 0
  | a :: as => a + B * eval B as

theorem eval_zero_digits {B : ℤ} (hB : B ≠ 0) (a : List ℤ)
    (ha : ∀ x ∈ a, x.natAbs < B.natAbs) (hz : eval B a = 0) :
    ∀ x ∈ a, x = 0 := by
  induction a with
  | nil => simp
  | cons a as ih =>
    simp only [eval] at hz
    have hd : B ∣ a := by
      refine ⟨-eval B as, ?_⟩
      rw [mul_neg]
      omega
    have ha0 : a = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (ha a (by simp))
    have ht : eval B as = 0 := by
      rw [ha0, zero_add] at hz
      exact (mul_eq_zero.mp hz).resolve_left hB
    intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · simpa [hx] using ha0
    · exact ih (fun y hy => ha y (List.mem_cons_of_mem _ hy)) ht x hx

theorem eval_abs_lt_pow (B : ℕ) (a : List ℤ)
    (ha : ∀ x ∈ a, x.natAbs < B) : (eval (B : ℤ) a).natAbs < B ^ a.length := by
  induction a with
  | nil => simp [eval]
  | cons a as ih =>
    have h1 : a.natAbs + 1 ≤ B := ha a (by simp)
    have h2 : (eval (B : ℤ) as).natAbs + 1 ≤ B ^ as.length :=
      ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
    have h3 : (eval (B : ℤ) (a :: as)).natAbs ≤
        a.natAbs + B * (eval (B : ℤ) as).natAbs := by
      simp only [eval]
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
        Int.natAbs_add_le a ((B : ℤ) * eval (B : ℤ) as)
    simp only [List.length_cons]
    apply Nat.lt_of_succ_le
    calc
      _ ≤ (a.natAbs + B * (eval (B : ℤ) as).natAbs) + 1 := Nat.succ_le_succ h3
      _ = a.natAbs + 1 + B * (eval (B : ℤ) as).natAbs := by ring
      _ ≤ B + B * (eval (B : ℤ) as).natAbs := Nat.add_le_add_right h1 _
      _ = B * ((eval (B : ℤ) as).natAbs + 1) := by ring
      _ ≤ B * B ^ as.length := Nat.mul_le_mul_left B h2
      _ = B ^ (as.length + 1) := by rw [pow_succ, mul_comm]

/-- The row index is represented in powers of B^K, the column index in
powers of B. The size bound ensures no overlapping digit intervals. -/
theorem eval_matrix_zero {B K : ℕ} (hB : 1 < B) (a : List (List ℤ))
    (hwidth : ∀ row ∈ a, row.length ≤ K)
    (hdigits : ∀ row ∈ a, ∀ x ∈ row, x.natAbs < B)
    (hz : eval ((B ^ K : ℕ) : ℤ) (a.map (eval (B : ℤ))) = 0) :
    ∀ row ∈ a, ∀ x ∈ row, x = 0 := by
  have hBn : (B : ℤ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
  have hpow : ((B ^ K : ℕ) : ℤ) ≠ 0 := by
    exact_mod_cast (pow_ne_zero K (show B ≠ 0 by omega))
  have hb : ∀ x ∈ a.map (eval (B : ℤ)), x.natAbs < (((B ^ K : ℕ) : ℤ)).natAbs := by
    intro x hx
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hx
    rw [Int.natAbs_natCast]
    exact (eval_abs_lt_pow B row (hdigits row hr)).trans_le
      (Nat.pow_le_pow_right (by omega) (hwidth row hr))
  intro row hr x hx
  have hrow : eval (B : ℤ) row = 0 :=
    eval_zero_digits hpow _ hb hz _ (List.mem_map_of_mem hr)
  exact eval_zero_digits hBn row (by simpa only [Int.natAbs_natCast] using hdigits row hr) hrow x hx

end KiwiLean.S0002.PackedIdentity
