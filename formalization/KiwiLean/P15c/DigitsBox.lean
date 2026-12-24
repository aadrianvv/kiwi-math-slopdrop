module

public import KiwiLean.P15c.Digits

/-!
The discrepancy of the reference box is a sum of functions of one
reference digit in each coordinate. No order compatibility of the digit
bijections with the field operations is needed.
-/
@[expose] public section
namespace KiwiLean.P15c
open Finset
open scoped Classical
noncomputable section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [Fintype V]
    {s q : ℕ} (m : ℕ) (c : Fin s → ℕ → Module.Dual F V)
    (σ : (Fin s × ℕ) → F ≃ Fin q)

/-- Signed count minus expected count on a half-open box. -/
def boxError (P : V → Fin s → ℝ) (N : ℝ) (lo hi : Fin s → ℝ) : ℝ :=
  (∑ x : V, ∏ j, if lo j ≤ P x j ∧ P x j < hi j then (1:ℝ) else 0) -
    N * ∏ j, (hi j - lo j)

/-- Input differences first detected at each specified position. -/
def detected (r : Fin s → ℕ) (v : V) : Prop :=
  ∀ j, (∀ i ∈ Ico 1 (r j), c j i v = 0) ∧ c j (r j) v ≠ 0

/-- The coefficient A(r) of §3. -/
def firstError (q : ℕ) (r : Fin s → ℕ) : ℝ :=
  ((univ.filter (detected c r)).card : ℝ) -
    (q:ℝ)^m * (q-1:ℝ)^s / (q:ℝ)^(∑ j, r j)

/-- The reference digits enter only in the comparison at the selected positions. -/
def digitTerm (r : Fin s → ℕ) (d : Fin s → Fin q) : ℝ :=
  (∑ v : V, ∏ j, if (∀ i ∈ Ico 1 (r j), c j i v = 0) ∧
      σ (j,r j) ((σ (j,r j)).symm (d j) + c j (r j) v) < d j then (1:ℝ) else 0) -
    (q:ℝ)^m * ∏ j, (d j).val / (q:ℝ)^(r j)

lemma digitTerm_zero [NeZero q] (r : Fin s → ℕ) (d : Fin s → Fin q)
    (j : Fin s) (hj : d j = 0) : digitTerm m c σ r d = 0 := by
  unfold digitTerm
  rw [sum_eq_zero, prod_eq_zero (mem_univ j) (by simp [hj]), mul_zero, sub_zero]
  intro v _
  exact prod_eq_zero (mem_univ j) (by simp [hj])

private lemma digit_lt_max {u : F ≃ Fin q} {d : Fin q} (hd : d.val = q-1) (a : F) :
    u (u.symm d + a) < d ↔ a ≠ 0 := by
  constructor
  · intro h ha
    simp [ha] at h
  · intro h
    have hne : u (u.symm d + a) ≠ d := by
      intro he
      have hh := congrArg u.symm he
      simp only [Equiv.symm_apply_apply] at hh
      exact h (add_eq_left.mp hh)
    exact lt_of_le_of_ne (show (u (u.symm d + a)).val ≤ d.val by omega) hne

lemma digitTerm_max (r : Fin s → ℕ) (d : Fin q) (hd : d.val = q-1) :
    digitTerm m c σ r (fun _ ↦ d) = firstError m c q r := by
  have hq : 1 ≤ q := by omega
  unfold digitTerm firstError
  simp_rw [digit_lt_max hd, Fintype.prod_ite_zero, prod_const_one]
  rw [sum_boole, prod_div_distrib, prod_pow_eq_pow_sum, prod_const, card_univ,
    Fintype.card_fin, hd, Nat.cast_sub hq, Nat.cast_one, mul_div_assoc]
  congr 4

/-- Digital points after truncation to the first m positions. -/
def digitalPoint (x : V) (j : Fin s) : ℝ :=
  trunc (fun i ↦ σ (j,i) (c j i x)) m

variable [NeZero q]

omit [Fintype V] in
private lemma shifted (x v : V) (j : Fin s) {a L : ℕ} (ha : 1 ≤ a)
    (hm : a+L ≤ m+1) :
    (if digitalPoint (a-1) c σ x j ≤ digitalPoint m c σ (x+v) j ∧
      digitalPoint m c σ (x+v) j < digitalPoint (a+L-1) c σ x j then (1:ℝ) else 0) =
    ∑ r ∈ Ico a (a+L), if (∀ i ∈ Ico 1 r, c j i v = 0) ∧
      σ (j,r) ((σ (j,r)).symm (σ (j,r) (c j r x)) + c j r v) < σ (j,r) (c j r x)
      then (1:ℝ) else 0 := by
  unfold digitalPoint
  rw [trunc_interval_sum _ _ ha hm]
  simp [firstLess, map_add]

/-- First-difference decomposition of the reference box discrepancy. -/
theorem boxError_eq_digitTerm (a : Fin s → ℕ) (L : ℕ) (ha : ∀ j, 1 ≤ a j)
    (hm : ∀ j, a j + L ≤ m+1) (x : V) :
    boxError (digitalPoint m c σ) ((q:ℝ)^m)
      (fun j ↦ digitalPoint (a j-1) c σ x j)
      (fun j ↦ digitalPoint (a j+L-1) c σ x j) =
    ∑ r ∈ Fintype.piFinset (fun j ↦ Ico (a j) (a j+L)),
      digitTerm m c σ r (fun j ↦ σ (j,r j) (c j (r j) x)) := by
  unfold boxError digitTerm
  rw [sum_sub_distrib, ← mul_sum]
  congr 1
  · rw [sum_comm]
    symm
    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun v ↦ ?_
    rw [show (Equiv.addLeft x) v = x+v by rfl]
    simp only [shifted m c σ x v _ (ha _) (hm _)]
    rw [prod_univ_sum]
  · congr 1
    unfold digitalPoint
    simp_rw [trunc_interval_length _ (ha _) L]
    exact prod_univ_sum _ _

end
end KiwiLean.P15c
