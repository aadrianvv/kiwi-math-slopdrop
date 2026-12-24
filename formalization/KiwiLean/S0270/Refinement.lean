module

public import KiwiLean.S0270.Trace

@[expose] public section

namespace KiwiLean.S0270

open scoped BigOperators

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
lemma killed_nonneg {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (W : Finset V) (x y : V) : 0 ≤ killed P W x y := by
  by_cases h : x ∈ W ∨ y ∈ W
  · simp [killed, h]
  · rw [killed, ite_eq_right h]
    exact hP x y

omit [Fintype V] in
lemma killed_mono {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    {W' W : Finset V} (hsub : W' ⊆ W) (x y : V) :
    killed P W x y ≤ killed P W' x y := by
  by_cases h : x ∈ W ∨ y ∈ W
  · rw [show killed P W x y = 0 by simp [killed, h]]
    exact killed_nonneg hP W' x y
  · have h' : ¬(x ∈ W' ∨ y ∈ W') := by
      intro hmem
      rcases hmem with hx | hy
      · exact h (Or.inl (hsub hx))
      · exact h (Or.inr (hsub hy))
    simp [killed, h, h']

lemma avoid_nonneg {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (W : Finset V) (n : ℕ) (x y : V) : 0 ≤ avoid P W n x y := by
  induction n generalizing x y with
  | zero => rw [avoid_zero]; split_ifs <;> norm_num
  | succ n ih =>
      rw [avoid_succ_end]
      exact Finset.sum_nonneg fun z _ ↦
        mul_nonneg (ih x z) (killed_nonneg hP W z y)

lemma avoid_mono {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    {W' W : Finset V} (hsub : W' ⊆ W) (n : ℕ) (x y : V) :
    avoid P W n x y ≤ avoid P W' n x y := by
  induction n generalizing x y with
  | zero => simp [avoid_zero]
  | succ n ih =>
      rw [avoid_succ_end, avoid_succ_end]
      apply Finset.sum_le_sum
      intro z _
      exact mul_le_mul (ih x z) (killed_mono hP hsub z y)
        (killed_nonneg hP W z y) (avoid_nonneg hP W' n x z)

lemma outside_subset_outside {W' W : Finset V} (hsub : W' ⊆ W) :
    outside W ⊆ outside W' := by
  intro z hz
  rw [mem_outside] at hz ⊢
  exact fun hz' ↦ hz (hsub hz')

def diagonalTerm (P : V → V → ℝ) (W : Finset V) (x z u : V) (n : ℕ) : ℝ :=
  P x z * (avoid P W n z u * P u x)

lemma diagonalTerm_nonneg {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    (W : Finset V) (x z u : V) (n : ℕ) : 0 ≤ diagonalTerm P W x z u n := by
  exact mul_nonneg (hP x z)
    (mul_nonneg (avoid_nonneg hP W n z u) (hP u x))

lemma diagonalTerm_mono {P : V → V → ℝ} (hP : ∀ x y, 0 ≤ P x y)
    {W' W : Finset V} (hsub : W' ⊆ W) (x z u : V) (n : ℕ) :
    diagonalTerm P W x z u n ≤ diagonalTerm P W' x z u n := by
  apply mul_le_mul_of_nonneg_left _ (hP x z)
  exact mul_le_mul_of_nonneg_right (avoid_mono hP hsub n z u) (hP u x)

lemma traceKernel_diagonal_mono {P : V → V → ℝ} {W' W : Finset V} {x : V}
    (hP : ∀ x y, 0 ≤ P x y) (hsub : W' ⊆ W) (hx : x ∈ W')
    (hsum : ∀ z u, z ∈ outside W → u ∈ outside W →
      Summable fun n ↦ diagonalTerm P W' x z u n) :
    traceKernel P W x x ≤ traceKernel P W' x x := by
  classical
  rw [traceKernel_eq_excursion (hsub hx), traceKernel_eq_excursion hx]
  apply add_le_add (le_refl _)
  change (∑ z ∈ outside W, ∑ u ∈ outside W, ∑' n, diagonalTerm P W x z u n) ≤
    ∑ z ∈ outside W', ∑ u ∈ outside W', ∑' n, diagonalTerm P W' x z u n
  calc
    (∑ z ∈ outside W, ∑ u ∈ outside W, ∑' n, diagonalTerm P W x z u n) ≤
        ∑ z ∈ outside W, ∑ u ∈ outside W, ∑' n, diagonalTerm P W' x z u n := by
      apply Finset.sum_le_sum
      intro z hz
      apply Finset.sum_le_sum
      intro u hu
      have hle (n : ℕ) : diagonalTerm P W x z u n ≤ diagonalTerm P W' x z u n :=
        diagonalTerm_mono hP hsub x z u n
      have hnew := hsum z u hz hu
      have hold : Summable fun n ↦ diagonalTerm P W x z u n :=
        Summable.of_nonneg_of_le (fun n ↦ diagonalTerm_nonneg hP W x z u n) hle hnew
      exact Summable.tsum_le_tsum hle hold hnew
    _ ≤ ∑ z ∈ outside W, ∑ u ∈ outside W', ∑' n, diagonalTerm P W' x z u n := by
      apply Finset.sum_le_sum
      intro z _
      apply Finset.sum_le_sum_of_subset_of_nonneg (outside_subset_outside hsub)
      intro u _ _
      exact tsum_nonneg fun n ↦ diagonalTerm_nonneg hP W' x z u n
    _ ≤ ∑ z ∈ outside W', ∑ u ∈ outside W', ∑' n, diagonalTerm P W' x z u n := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (outside_subset_outside hsub)
      intro z _ _
      apply Finset.sum_nonneg
      intro u _
      exact tsum_nonneg fun n ↦ diagonalTerm_nonneg hP W' x z u n

end

end KiwiLean.S0270
