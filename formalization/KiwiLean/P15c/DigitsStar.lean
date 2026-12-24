module

public import KiwiLean.P15c.DigitsBox

/-! Star discrepancy, rectangular discrepancies, and truncation. -/
@[expose] public section
namespace KiwiLean.P15c
open Finset
noncomputable section

variable {V F : Type} [Fintype V] {s q : ℕ}

/-- An upper bound for the unnormalized star discrepancy of the points,
where the nominal total mass N is the number of inputs. -/
def StarBound (P : V → Fin s → ℝ) (N D : ℝ) : Prop :=
  ∀ a : Fin s → ℝ, (∀ j, 0 ≤ a j) → (∀ j, a j ≤ 1) →
    |(∑ x : V, ∏ j, if P x j < a j then (1:ℝ) else 0) - N * ∏ j, a j| ≤ D

private lemma split_product (lo hi : Fin s → ℝ) (f : Fin s → ℝ → ℝ) :
    (∏ j, (f j (hi j) - f j (lo j))) =
    ∑ S ∈ (univ : Finset (Fin s)).powerset, (-1:ℝ)^S.card *
      ∏ j, f j (if j ∈ S then lo j else hi j) := by
  rw [prod_sub]
  refine sum_congr rfl fun S _ ↦ ?_
  have h (j : Fin s) : f j (if j ∈ S then lo j else hi j) =
      if j ∈ S then f j (lo j) else f j (hi j) := by split <;> rfl
  simp_rw [h]
  rw [prod_ite, filter_mem_eq_inter, univ_inter, filter_notMem_eq_sdiff, mul_assoc,
    mul_comm (∏ i ∈ univ \ S, f i (hi i))]

lemma StarBound.box {P : V → Fin s → ℝ} {N D : ℝ} (h : StarBound P N D)
    {lo hi : Fin s → ℝ} (hl : ∀ j, 0 ≤ lo j) (hh : ∀ j, hi j ≤ 1) (hle : ∀ j, lo j ≤ hi j) :
    |boxError P N lo hi| ≤ 2^s * D := by
  let a (S : Finset (Fin s)) (j : Fin s) := if j ∈ S then lo j else hi j
  have he (x : V) :
      (∏ j, if lo j ≤ P x j ∧ P x j < hi j then (1:ℝ) else 0) =
      ∑ S ∈ (univ : Finset (Fin s)).powerset, (-1:ℝ)^S.card *
        ∏ j, if P x j < a S j then (1:ℝ) else 0 := by
    refine Eq.trans ?_ (split_product lo hi (fun j z ↦ if P x j < z then (1:ℝ) else 0))
    refine prod_congr rfl fun j _ ↦ ?_
    have := hle j
    split_ifs <;> norm_num <;> grind
  have hv : (∏ j, (hi j - lo j)) =
      ∑ S ∈ (univ : Finset (Fin s)).powerset, (-1:ℝ)^S.card * ∏ j, a S j :=
    split_product lo hi (fun _ z ↦ z)
  unfold boxError
  simp_rw [he, hv]
  rw [sum_comm, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [show (2:ℝ)^s = ((univ : Finset (Fin s)).powerset.card : ℝ) by simp,
    ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ D fun S _ ↦ ?_
  rw [← mul_sum, mul_left_comm N, ← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact h (a S) (fun j ↦ by unfold a; split; exact hl j; exact (hl j).trans (hle j))
    (fun j ↦ by unfold a; split; exact (hle j).trans (hh j); exact hh j)

theorem digitTerm_bound [Field F] [AddCommGroup V] [Module F V] [NeZero q]
    (m : ℕ) (c : Fin s → ℕ → Module.Dual F V) (σ : (Fin s × ℕ) → F ≃ Fin q)
    (a : Fin s → ℕ) (L : ℕ) (ha : ∀ j, 1 ≤ a j) (hm : ∀ j, a j + L ≤ m+1)
    {D : ℝ} (h : StarBound (digitalPoint m c σ) ((q:ℝ)^m) D) (x : V) :
    |∑ r ∈ Fintype.piFinset (fun j ↦ Ico (a j) (a j+L)),
      digitTerm m c σ r (fun j ↦ σ (j,r j) (c j (r j) x))| ≤ 2^s * D := by
  rw [← boxError_eq_digitTerm m c σ a L ha hm x]
  exact h.box (fun _ ↦ trunc_nonneg _ _) (fun _ ↦ (trunc_lt_one _ _).le)
    (fun _ ↦ trunc_mono _ (by omega))

private lemma volume_shift {a b : Fin s → ℝ} {e : ℝ} (ha : ∀ j, 0 ≤ a j)
    (hb : ∀ j, b j ≤ 1) (hab : ∀ j, a j ≤ b j) (he : ∀ j, b j ≤ a j + e)
    (S : Finset (Fin s)) : (∏ j ∈ S, b j) - ∏ j ∈ S, a j ≤ S.card * e := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [prod_insert hj, prod_insert hj, card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one]
    have h₁ : ∏ i ∈ S, b i ≤ 1 :=
      prod_le_one₀ (fun i _ ↦ (ha i).trans (hab i)) (fun i _ ↦ hb i)
    have h₂ : (∏ i ∈ S, a i) ≤ ∏ i ∈ S, b i :=
      prod_le_prod₀ (fun i _ ↦ ha i) (fun i _ ↦ hab i)
    have h₃ := mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (hab j))
    have h₄ := mul_le_mul_of_nonneg_right ((hab j).trans (hb j)) (sub_nonneg.mpr h₂)
    linarith only [ih, h₃, h₄, he j]

private lemma count_mono {P Q : V → Fin s → ℝ} {a b : Fin s → ℝ}
    (h : ∀ x j, P x j < a j → Q x j < b j) :
    (∑ x : V, ∏ j, if P x j < a j then (1:ℝ) else 0) ≤
      ∑ x : V, ∏ j, if Q x j < b j then (1:ℝ) else 0 := by
  refine sum_le_sum fun x _ ↦ prod_le_prod₀ (fun _ _ ↦ by split <;> norm_num) ?_
  intro j _
  have := h x j
  split_ifs <;> norm_num ; grind

/-- Truncating coordinates downwards by at most 1/N costs at most s in
unnormalized discrepancy. Enlarging the upper endpoints handles expansions
with an infinite maximal tail as well. -/
theorem StarBound.truncate {P Q : V → Fin s → ℝ} {N D : ℝ} (h : StarBound P N D)
    (hN : 0 < N) (hp : ∀ x j, P x j < 1)
    (hl : ∀ x j, Q x j ≤ P x j) (hu : ∀ x j, P x j ≤ Q x j + 1/N) :
    StarBound Q N (D+s) := by
  intro a ha ha'
  let b (j : Fin s) := min (a j + 1/N) 1
  have he (j : Fin s) : b j ≤ a j + 1/N := min_le_left _ _
  have hb (j : Fin s) : b j ≤ 1 := min_le_right _ _
  have hab (j : Fin s) : a j ≤ b j := le_min (le_add_of_nonneg_right (by positivity)) (ha' j)
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hc := count_mono (P := P) (Q := Q) (a := a) (b := a)
      fun x j hx ↦ lt_of_le_of_lt (hl x j) hx
    linarith only [hc, (abs_le.mp (h a ha ha')).1, Nat.cast_nonneg (α := ℝ) s]
  · have hc := count_mono (P := Q) (Q := P) (a := a) (b := b)
      fun x j hx ↦ lt_min (lt_of_le_of_lt (hu x j) (add_lt_add_left hx _)) (hp x j)
    have hv := mul_le_mul_of_nonneg_left (volume_shift ha hb hab he univ) hN.le
    rw [card_univ, Fintype.card_fin, mul_left_comm N, mul_one_div_cancel hN.ne'] at hv
    have h' := (abs_le.mp (h b (fun j ↦ (ha j).trans (hab j)) hb)).2
    linarith only [hc, hv, h']

end
end KiwiLean.P15c
