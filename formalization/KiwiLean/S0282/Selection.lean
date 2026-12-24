module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace KiwiLean.S0282

open scoped BigOperators

noncomputable section

theorem exists_large_cell_of_weighted_bad_bound {ι : Type*} [Fintype ι]
    (size bad : ι → ℝ) (N Q η : ℝ) (hN : 0 < N) (hQ : 0 < Q) (hη : 0 ≤ η)
    (hsize_nonneg : ∀ s, 0 ≤ size s) (hbad_nonneg : ∀ s, 0 ≤ bad s)
    (hsize : ∑ s, size s = N)
    (hcauchy : N ^ 2 / Q ≤ ∑ s, (size s) ^ 2)
    (hbad : ∑ s, bad s ≤ 4 * (η + Q / N) * N ^ 2 / Q) :
    ∃ s, N / (2 * Q) ≤ size s ∧
      bad s ≤ 8 * (η + Q / N) * (size s) ^ 2 := by
  classical
  let large := Finset.univ.filter fun s ↦ N / (2 * Q) ≤ size s
  let small := Finset.univ.filter fun s ↦ ¬N / (2 * Q) ≤ size s
  have hthreshold : 0 ≤ N / (2 * Q) := by positivity
  have hsmall_size : ∑ s ∈ small, size s ≤ N := by
    calc
      ∑ s ∈ small, size s ≤ ∑ s, size s := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · exact Finset.filter_subset _ _
        · intro s _ _
          exact hsize_nonneg s
      _ = N := hsize
  have hsmall_sq : ∑ s ∈ small, (size s) ^ 2 ≤ N ^ 2 / (2 * Q) := by
    calc
      ∑ s ∈ small, (size s) ^ 2 ≤ ∑ s ∈ small, (N / (2 * Q)) * size s := by
        apply Finset.sum_le_sum
        intro s hs
        have hslt : size s < N / (2 * Q) := by
          have := (Finset.mem_filter.mp hs).2
          exact lt_of_not_ge this
        nlinarith [mul_nonneg (hsize_nonneg s) (sub_nonneg.mpr hslt.le)]
      _ = (N / (2 * Q)) * ∑ s ∈ small, size s := by rw [Finset.mul_sum]
      _ ≤ (N / (2 * Q)) * N :=
        mul_le_mul_of_nonneg_left hsmall_size hthreshold
      _ = N ^ 2 / (2 * Q) := by field_simp
  have hsplit : (∑ s ∈ large, (size s) ^ 2) + (∑ s ∈ small, (size s) ^ 2) =
      ∑ s, (size s) ^ 2 := by
    simpa [large, small] using
      (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun s ↦ N / (2 * Q) ≤ size s) (fun s ↦ (size s) ^ 2))
  have hlarge_sq : N ^ 2 / (2 * Q) ≤ ∑ s ∈ large, (size s) ^ 2 := by
    have hhalf : N ^ 2 / Q = 2 * (N ^ 2 / (2 * Q)) := by field_simp
    linarith
  have hlarge_ne : large.Nonempty := by
    apply Finset.nonempty_of_ne_empty
    intro hempty
    rw [hempty] at hlarge_sq
    simp only [Finset.sum_empty] at hlarge_sq
    have : 0 < N ^ 2 / (2 * Q) := by positivity
    linarith
  by_contra h
  have hnone : ∀ s ∈ large, 8 * (η + Q / N) * (size s) ^ 2 < bad s := by
    intro s hs
    have hlarge_s : N / (2 * Q) ≤ size s := (Finset.mem_filter.mp hs).2
    by_contra hgood
    exact h ⟨s, hlarge_s, le_of_not_gt hgood⟩
  have hlarge_bad : 8 * (η + Q / N) * (∑ s ∈ large, (size s) ^ 2) <
      ∑ s ∈ large, bad s := by
    rw [Finset.mul_sum]
    exact Finset.sum_lt_sum_of_nonempty hlarge_ne hnone
  have htotal_bad : ∑ s ∈ large, bad s ≤ ∑ s, bad s := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · exact Finset.filter_subset _ _
    · intro s _ _
      exact hbad_nonneg s
  have hfactor : 0 ≤ 8 * (η + Q / N) := by positivity
  have hscaled := mul_le_mul_of_nonneg_left hlarge_sq hfactor
  have hid : 8 * (η + Q / N) * (N ^ 2 / (2 * Q)) =
      4 * (η + Q / N) * N ^ 2 / Q := by field_simp; ring
  rw [hid] at hscaled
  linarith

def cell {α ι : Type*} [DecidableEq ι] (E : Finset α) (f : α → ι) (s : ι) : Finset α :=
  E.filter fun x ↦ f x = s

def sameCellBad {α ι : Type*} [DecidableEq ι] [DecidableEq α]
    (f : α → ι) (B : Finset (α × α)) (s : ι) : Finset (α × α) :=
  B.filter fun p ↦ f p.1 = s ∧ f p.2 = s

lemma sum_cell_card {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Finset α) (f : α → ι) :
    ∑ s, (cell E f s).card = E.card := by
  classical
  symm
  simpa [cell] using
    (Finset.card_eq_sum_card_fiberwise (s := E) (t := Finset.univ) (f := f)
      (by intro x hx; simp))

lemma div_card_le_sum_cell_card_sq {α ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Finset α) (f : α → ι) (hQ : 0 < (Fintype.card ι : ℝ)) :
    (E.card : ℝ) ^ 2 / (Fintype.card ι : ℝ) ≤
      ∑ s, ((cell E f s).card : ℝ) ^ 2 := by
  classical
  have hsizeNat := sum_cell_card E f
  have hsize : ∑ s, ((cell E f s).card : ℝ) = (E.card : ℝ) := by
    exact_mod_cast hsizeNat
  have h := sq_sum_le_card_mul_sum_sq
    (s := (Finset.univ : Finset ι)) (f := fun s ↦ ((cell E f s).card : ℝ))
  simp only [Finset.card_univ] at h
  rw [hsize] at h
  apply (div_le_iff₀ hQ).2
  simpa [mul_comm] using h

theorem exists_large_syndrome_cell {α ι : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (E : Finset α) (f : α → ι) (B : Finset (α × α)) (η : ℝ)
    (hE : 0 < E.card) (hι : 0 < Fintype.card ι) (hη : 0 ≤ η)
    (hbad : ∑ s, ((sameCellBad f B s).card : ℝ) ≤
      4 * (η + (Fintype.card ι : ℝ) / (E.card : ℝ)) * (E.card : ℝ) ^ 2 /
        (Fintype.card ι : ℝ)) :
    ∃ s, (E.card : ℝ) / (2 * (Fintype.card ι : ℝ)) ≤ (cell E f s).card ∧
      (sameCellBad f B s).card ≤
        8 * (η + (Fintype.card ι : ℝ) / (E.card : ℝ)) * ((cell E f s).card : ℝ) ^ 2 := by
  classical
  have hEReal : (0 : ℝ) < E.card := by exact_mod_cast hE
  have hQReal : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hι
  apply exists_large_cell_of_weighted_bad_bound
    (fun s ↦ ((cell E f s).card : ℝ)) (fun s ↦ ((sameCellBad f B s).card : ℝ))
    (E.card : ℝ) (Fintype.card ι : ℝ) η hEReal hQReal hη
  · intro s
    positivity
  · intro s
    positivity
  · exact_mod_cast sum_cell_card E f
  · exact div_card_le_sum_cell_card_sq E f hQReal
  · exact hbad

end

end KiwiLean.S0282
