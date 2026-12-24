module

public import KiwiLean.P6a.Pyramid

/-! Summing the layers of the discrete pyramids via a telescoping power bound. -/

@[expose] public section
namespace KiwiLean.P6a
open Finset

/-- Left endpoint estimate for the sum of the powers of the layer heights. -/
private theorem layer_sum {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    x * (k : ℝ) ^ n / n ≤
      ∑ t ∈ range (⌊(k : ℝ) * x⌋₊ + 1), ((k - ⌊(t : ℝ) / x⌋₊ : ℕ) : ℝ) ^ (n - 1) := by
  let h (t : ℕ) := max ((k : ℝ) - t / x) 0
  let N := ⌊(k : ℝ) * x⌋₊ + 1
  have h₀ (t : ℕ) : 0 ≤ h t := le_max_right _ _
  have hstart : h 0 = k := by simp [h]
  have hend : h N = 0 := by
    apply max_eq_right
    rw [sub_nonpos, le_div_iff₀ hx]
    simpa [N] using (Nat.lt_floor_add_one (k * x)).le
  have step (t : ℕ) (ht : t ∈ range N) :
      h t ^ n - h (t + 1) ^ n ≤
        1 / x * n * ((k - ⌊(t : ℝ) / x⌋₊ : ℕ) : ℝ) ^ (n - 1) := by
    have hmono : h (t+1) ≤ h t := by
      exact max_le_max (sub_le_sub_left (div_le_div_of_nonneg_right
        (by exact_mod_cast Nat.le_succ t) hx.le) _) le_rfl
    have hdiff : h t - h (t+1) ≤ 1 / x := by
      rw [sub_le_iff_le_add]
      apply max_le
      · have hb : (k : ℝ) - (↑(t+1 : ℕ) : ℝ) / x ≤ h (t+1) := le_max_left _ _
        rw [Nat.cast_add, Nat.cast_one, add_div] at hb
        linarith only [hb]
      · exact add_nonneg (by positivity) (h₀ _)
    have htk : (t : ℝ) / x ≤ k := by
      rw [div_le_iff₀ hx]
      have ht' : t ≤ ⌊(k : ℝ) * x⌋₊ := Nat.le_of_lt_succ (mem_range.mp ht)
      exact le_trans (Nat.cast_le.mpr ht') (Nat.floor_le (by positivity))
    have hround : h t ≤ ((k - ⌊(t : ℝ) / x⌋₊ : ℕ) : ℝ) := by
      rw [Nat.cast_sub (Nat.floor_le_of_le htk)]
      exact (max_eq_left (sub_nonneg.mpr htk)).le.trans
        (sub_le_sub_left (Nat.floor_le (by positivity)) _)
    refine (le_abs_self _).trans ((abs_pow_sub_pow_le _ _ _).trans ?_)
    rw [abs_of_nonneg (sub_nonneg.mpr hmono), abs_of_nonneg (h₀ _),
      abs_of_nonneg (h₀ _), max_eq_left hmono]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hdiff (by positivity))
      (pow_le_pow_left₀ (h₀ _) hround _) (pow_nonneg (h₀ _) _) (by positivity)
  have ht := sum_le_sum step
  rw [sum_range_sub' (fun t ↦ h t ^ n), hstart, hend, zero_pow hn.ne', sub_zero, ← mul_sum] at ht
  rw [div_le_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left ht hx.le).trans ?_
  unfold N
  field_simp
  exact le_rfl

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]

/-- Transfer lower bounds on the counts on the facets to the total count.
This argument works for both clique and stable-set polytopes. -/
theorem pyramid_count_lower {x a : V → ℝ} (hx : ∀ i, 0 < x i) (ha : ∀ i, 0 ≤ a i)
    {C : V → ℕ → ℕ} {D : ℕ → ℕ} (hm : ∀ i, Monotone (C i))
    (hpyr : ∀ k L : ℕ, (∑ i, ∑ t ∈ range (⌊(k:ℝ)*x i⌋₊+1),
      C i (k - ⌊(t:ℝ)/x i⌋₊ + L)) ≤ D (k+L+Fintype.card V))
    (hl : ∀ i, ∃ L : ℕ, ∀ k : ℕ,
      a i * (k:ℝ)^Fintype.card {j : V // j ≠ i} ≤ (C i (k+L):ℝ)) :
    ∃ L : ℕ, ∀ k : ℕ, ((∑ i, x i * a i) / Fintype.card V) * (k:ℝ)^Fintype.card V ≤
      (D (k+L):ℝ) := by
  choose L hL using hl
  let M := univ.sup L
  refine ⟨M + Fintype.card V, fun k ↦ ?_⟩
  rw [← Nat.add_assoc]
  refine le_trans ?_ (Nat.cast_le.mpr (hpyr k M))
  rw [div_eq_mul_inv, sum_mul, sum_mul, Nat.cast_sum]
  apply sum_le_sum
  intro i _
  rw [Nat.cast_sum]
  have hi : L i ≤ M := le_sup (mem_univ i)
  have hc : Fintype.card {j : V // j ≠ i} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl (fun j ↦ j = i), Fintype.card_subtype_eq]
  calc
    _ = a i * (x i * (k : ℝ) ^ Fintype.card V / Fintype.card V) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (layer_sum (hx i) (Fintype.card_pos (α := V)) k) (ha i)
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro t _
      rw [← hc]
      exact (hL i _).trans (Nat.cast_le.mpr (hm i (Nat.add_le_add_left hi _)))

/-- A feasible apex and lower bounds on all coordinate facets give a
lower bound on the grid counts of the entire graph. -/
theorem grid_pyramid {G : SimpleGraph V} {x : V → ℝ}
    (hx : ∀ i, 0 < x i) (hf : Feasible G x) {a : V → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hl : ∀ i, GridLower (dropVertex G i) (a i)) :
    GridLower G ((∑ i, x i * a i) / Fintype.card V) := by
  exact pyramid_count_lower (C := fun i k ↦ (grid (dropVertex G i) k).card)
    (D := fun k ↦ (grid G k).card) hx ha
    (fun _ _ _ h ↦ card_le_card (grid_mono _ h)) (pyramid hx hf) hl

end KiwiLean.P6a
