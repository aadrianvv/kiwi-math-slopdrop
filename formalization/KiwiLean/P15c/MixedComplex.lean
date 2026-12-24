module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Extension of the discrepancy estimate on products of subsets to complex
product weights. Only finite sums are used. -/

@[expose] public section
namespace KiwiLean.P15c
open Finset

private theorem abs_sum_control (T : Finset ℕ) (g : ℕ → ℝ) {D : ℝ}
    (h : ∀ S ⊆ T, |∑ x ∈ S, g x| ≤ D) :
    ∑ x ∈ T, |g x| ≤ D + D := by
  let p (x : ℕ) := 0 ≤ g x
  rw [← sum_filter_add_sum_filter_not T p]
  apply add_le_add
  · refine le_trans (b := ∑ x ∈ T.filter p, g x) ?_
      (le_trans (le_abs_self _) (h _ (filter_subset _ _)))
    exact le_of_eq (sum_congr rfl fun _ hx => abs_of_nonneg (mem_filter.mp hx).2)
  · refine le_trans (b := -(∑ x ∈ T.filter fun x => ¬p x, g x)) ?_
      (le_trans (neg_le_abs _) (h _ (filter_subset _ _)))
    rw [← sum_neg_distrib]
    exact le_of_eq (sum_congr rfl fun _ hx => abs_of_neg (not_le.mp (mem_filter.mp hx).2))

/-- Control of all subset sums bounds the total variation by separating
the positive and negative contributions in each real component. -/
private theorem complex_weighted (T : Finset ℕ) (f z : ℕ → ℂ) {D B : ℝ}
    (h : ∀ S ⊆ T, ‖∑ x ∈ S, f x‖ ≤ D) (hB : 0 ≤ B)
    (hz : ∀ x ∈ T, ‖z x‖ ≤ B) :
    ‖∑ x ∈ T, f x * z x‖ ≤ (4 * B) * D := by
  have hr := abs_sum_control T (fun x => (f x).re) (D := D) fun S hS => by
    rw [← Complex.re_sum]
    exact (Complex.abs_re_le_norm _).trans (h S hS)
  have hi := abs_sum_control T (fun x => (f x).im) (D := D) fun S hS => by
    rw [← Complex.im_sum]
    exact (Complex.abs_im_le_norm _).trans (h S hS)
  calc
    _ ≤ ∑ x ∈ T, ‖f x * z x‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ T, (|(f x).re| + |(f x).im|) * B := by
      refine sum_le_sum fun x hx => ?_
      rw [norm_mul]
      exact mul_le_mul (Complex.norm_le_abs_re_add_abs_im _) (hz x hx) (norm_nonneg _)
        (add_nonneg (abs_nonneg _) (abs_nonneg _))
    _ ≤ ((D + D) + (D + D)) * B := by
      rw [← sum_mul, sum_add_distrib]
      exact mul_le_mul_of_nonneg_right (add_le_add hr hi) hB
    _ = _ := by ring

/-- Group the terms by a single coordinate before applying the variation estimate. -/
private theorem one_coordinate {X : Type} (T : Finset X) (U : Finset ℕ)
    (p : X → ℕ) (f : X → ℂ) (z : ℕ → ℂ) {D B : ℝ}
    (hp : ∀ x ∈ T, p x ∈ U)
    (h : ∀ S ⊆ U, ‖∑ x ∈ T with p x ∈ S, f x‖ ≤ D) (hB : 0 ≤ B)
    (hz : ∀ y ∈ U, ‖z y‖ ≤ B) :
    ‖∑ x ∈ T, f x * z (p x)‖ ≤ (4 * B) * D := by
  let g (y : ℕ) := ∑ x ∈ T with p x = y, f x
  have hs (S : Finset ℕ) (hS : S ⊆ U) : ‖∑ y ∈ S, g y‖ ≤ D := by
    have e : ∑ y ∈ S, g y = ∑ x ∈ T with p x ∈ S, f x := by
      rw [← sum_fiberwise_of_maps_to (g := p) (t := S) (s := T.filter fun x => p x ∈ S)
        (fun _ hx => (mem_filter.mp hx).2) f]
      refine sum_congr rfl fun y hy => ?_
      unfold g
      congr 1
      ext x
      simp only [mem_filter]
      exact ⟨fun ⟨hx, hxy⟩ => ⟨⟨hx, hxy.symm ▸ hy⟩, hxy⟩, fun h => ⟨h.1.1, h.2⟩⟩
    rw [e]
    exact h S hS
  rw [← sum_fiberwise_of_maps_to hp]
  refine le_trans (le_of_eq ?_) (complex_weighted U g z hs hB hz)
  congr 1
  refine sum_congr rfl fun y _ => ?_
  unfold g
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]

/-- Equation (3) from (2), allowing any common upper bound on the weights. -/
theorem weighted_of_subsets {s : ℕ} {G : Fin s → Finset ℕ}
    {A : (Fin s → ℕ) → ℝ} {D : ℝ}
    (h : ∀ S : Fin s → Finset ℕ, (∀ j, S j ⊆ G j) →
      |∑ r ∈ Fintype.piFinset S, A r| ≤ 2^s * D)
    (z : Fin s → ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hz : ∀ j, ∀ r ∈ G j, ‖z j r‖ ≤ B) :
    ‖∑ r ∈ Fintype.piFinset G, (A r : ℂ) * ∏ j, z j (r j)‖ ≤ 8^s * D * B^s := by
  have aux (J : Finset (Fin s)) (S : Fin s → Finset ℕ) (hS : ∀ j, S j ⊆ G j) :
      ‖∑ r ∈ Fintype.piFinset S, (A r : ℂ) * ∏ j ∈ J, z j (r j)‖ ≤
      (4 * B)^J.card * (2^s * D) := by
    induction J using Finset.induction_on generalizing S with
    | empty =>
      simp only [prod_empty, mul_one, card_empty, pow_zero, one_mul, ← Complex.ofReal_sum,
        Complex.norm_real, Real.norm_eq_abs]
      exact h S hS
    | @insert i J hi ih =>
      simp only [prod_insert hi, card_insert_of_notMem hi, pow_succ', mul_assoc]
      let f (r : Fin s → ℕ) := (A r : ℂ) * ∏ j ∈ J, z j (r j)
      have e (r : Fin s → ℕ) :
          (A r : ℂ) * (z i (r i) * ∏ j ∈ J, z j (r j)) = f r * z i (r i) := by
        unfold f
        rw [mul_comm (z i _), mul_assoc]
      simp_rw [e]
      rw [← mul_assoc 4 B]
      refine one_coordinate _ (S i) (fun r => r i) f (z i)
        (fun _ hr => Fintype.mem_piFinset.mp hr i) ?_ hB (fun r hr => hz i r (hS i hr))
      intro U hU
      let S' (j : Fin s) := if j = i then U else S j
      have hsub (j : Fin s) : S' j ⊆ S j := by
        by_cases e : j = i
        · subst j
          simpa [S'] using hU
        · simp [S', e]
      have he : (Fintype.piFinset S).filter (fun r => r i ∈ U) = Fintype.piFinset S' := by
        ext r
        simp only [mem_filter, Fintype.mem_piFinset]
        constructor
        · rintro ⟨hr, hu⟩ j
          by_cases e : j = i
          · subst j
            simpa [S'] using hu
          · simpa [S', e] using hr j
        · exact fun hr => ⟨fun j => hsub j (hr j), by simpa [S'] using hr i⟩
      rw [he]
      exact ih S' fun j => (hsub j).trans (hS j)
  refine (aux univ G (fun _ => Subset.rfl)).trans_eq ?_
  rw [card_univ, Fintype.card_fin, mul_pow, show (8 : ℝ) = 4*2 by norm_num, mul_pow]
  ring

end KiwiLean.P15c
