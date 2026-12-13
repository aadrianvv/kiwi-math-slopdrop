import KiwiLean.P15c.Blocks
import KiwiLean.P15c.DigitsStar

/-! A dependent family of prefixes gives an empty grid box of large volume.
The digit relabelings can be arbitrary bijections at the individual positions. -/

namespace KiwiLean.P15c
open Finset

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] {s q m t : ℕ}

/-- If every assignment to a family of forms is realized, the forms are
independent, as seen by testing relations on the unit coordinate vectors. -/
private lemma missing_assignment {ι : Type} [Fintype ι] {u : ι → Module.Dual F V}
    (hu : ¬ LinearIndependent F u) : ∃ y : ι → F, ∀ x : V, ¬ ∀ i, u i x = y i := by
  classical
  by_contra! h
  apply hu
  refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
  obtain ⟨x, hx⟩ := h (fun j ↦ if j = i then 1 else 0)
  have he := DFunLike.congr_fun hg x
  simpa [LinearMap.sum_apply, LinearMap.smul_apply, hx] using he

/-- Membership in the half-open cell cut out by y forces agreement of all
the indicated digits. The strict upper bound handles adjacent cells. -/
lemma prefix_of_mem_cell [NeZero q] {x y : ℕ → Fin q} {a : ℕ} (hm : a ≤ m)
    (hl : trunc y a ≤ trunc x m) (hu : trunc x m < trunc y a + 1 / (q : ℝ) ^ a) :
    ∀ i, 1 ≤ i → i ≤ a → x i = y i := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  induction a with
  | zero => intro i hi hi'; omega
  | succ a ih =>
    have he := ih (by omega) ((trunc_mono y (Nat.le_succ a)).trans hl)
      (hu.trans_le (trunc_tail y (Nat.le_succ a)))
    intro i hi hi'
    rcases Nat.eq_or_lt_of_le hi' with rfl | hlower
    · have hprefix : trunc x a = trunc y a := by
        refine sum_congr rfl fun r hr ↦ ?_
        obtain ⟨hr, hr'⟩ := mem_Ico.mp hr
        rw [he r hr (by omega)]
      have h₁ : trunc x (a+1) < trunc y (a+1) + 1 / (q : ℝ) ^ (a+1) :=
        (trunc_mono x hm).trans_lt hu
      have h₂ : trunc y (a+1) < trunc x (a+1) + 1 / (q : ℝ) ^ (a+1) :=
        (hl.trans_lt (lt_add_of_pos_right _ (by positivity : 0 < 1 / (q : ℝ) ^ m))).trans_le
          (trunc_tail x hm)
      rw [trunc_succ, trunc_succ, hprefix, add_assoc, ← add_div, add_lt_add_iff_left,
        div_lt_div_iff_of_pos_right (by positivity)] at h₁ h₂
      have h₃ : (x (a+1)).val < (y (a+1)).val + 1 := by exact_mod_cast h₁
      have h₄ : (y (a+1)).val < (x (a+1)).val + 1 := by exact_mod_cast h₂
      omega
    · exact he i hi (by omega)

variable [Fintype V] {c : Fin s → ℕ → Module.Dual F V}
    {σ : (Fin s × ℕ) → F ≃ Fin q} {D : ℝ}

/-- The empty grid cell for a dependent prefix family has expected mass
`q^m / q^(∑ j, a j)`. -/
private lemma empty_cell [NeZero q] (a : Fin s → ℕ) (ha : (∑ j, a j) ≤ m)
    (hdep : ¬ LinearIndependent F
      (fun p : (j : Fin s) × Fin (a j) ↦ c p.1 (p.2.val + 1)))
    (h : StarBound (digitalPoint m c σ) ((q : ℝ) ^ m) D) :
    (q : ℝ) ^ m / (q : ℝ) ^ (∑ j, a j) ≤ 2 ^ s * D := by
  have hq : 0 < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  obtain ⟨y, hy⟩ := missing_assignment hdep
  let digits (j : Fin s) (i : ℕ) := σ (j, i)
    (if hi : i - 1 < a j then y ⟨j, ⟨i - 1, hi⟩⟩ else 0)
  let lo (j : Fin s) := trunc (digits j) (a j)
  let hi (j : Fin s) := lo j + 1 / (q : ℝ) ^ (a j)
  have hempty (x : V) :
      ¬ ∀ j, lo j ≤ digitalPoint m c σ x j ∧ digitalPoint m c σ x j < hi j := by
    intro hx
    apply hy x
    rintro ⟨j, i⟩
    have hj : a j ≤ m := (single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (mem_univ j)).trans ha
    have he := prefix_of_mem_cell (x := fun r ↦ σ (j, r) (c j r x)) (y := digits j) hj
      (hx j).1 (hx j).2 (i.val + 1) (by omega) (by omega)
    apply (σ (j, i.val + 1)).injective
    simpa [digits, i.isLt] using he
  have hh (j : Fin s) : hi j ≤ 1 := by
    have h₀ := trunc_tail (digits j) (Nat.zero_le (a j))
    simpa [trunc, hi, lo] using h₀
  have hb := h.box (lo := lo) (hi := hi) (fun _ ↦ trunc_nonneg _ _) hh
    (fun j ↦ le_add_of_nonneg_right (by positivity))
  unfold boxError at hb
  simp_rw [Fintype.prod_ite_zero, prod_const_one, ite_eq_right (hempty _)] at hb
  simp only [hi, add_sub_cancel_left, sum_const_zero, zero_sub, abs_neg, prod_div_distrib,
    prod_const_one, prod_pow_eq_pow_sum, mul_one_div] at hb
  exact (le_abs_self _).trans hb

/-- Failure of prefix independence at parameter k forces discrepancy at least
`q^k / 2^s`, in unnormalized units. -/
theorem dependent_prefix_bound {k : ℕ} (hq : 2 ≤ q) (hk : k ≤ m)
    (hdep : ¬ PrefixIndependent F c m k)
    (h : StarBound (digitalPoint m c σ) ((q : ℝ) ^ m) D) :
    (q : ℝ) ^ k ≤ 2 ^ s * D := by
  let : NeZero q := ⟨by omega⟩
  have hq' : 1 ≤ (q : ℝ) := Nat.one_le_cast.mpr (by omega)
  unfold PrefixIndependent at hdep
  push Not at hdep
  obtain ⟨a, ha, hdep⟩ := hdep
  refine le_trans ?_ (empty_cell a (by omega) hdep h)
  rw [le_div_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_right₀ hq' (by omega)

/-- Apply the previous estimate one step below the least quality parameter. -/
theorem empty_prefix_bound (hq : 2 ≤ q) (ht : t ≤ m)
    (hdep : ¬ PrefixIndependent F c m (t - 1))
    (h : StarBound (digitalPoint m c σ) ((q : ℝ) ^ m) D) :
    (q : ℝ) ^ (t - 1) ≤ 2 ^ s * D :=
  dependent_prefix_bound hq (by omega) hdep h

end KiwiLean.P15c
