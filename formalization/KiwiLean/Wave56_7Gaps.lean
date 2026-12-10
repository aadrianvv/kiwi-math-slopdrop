module

public import KiwiLean.Wave56_7Interlace
public import KiwiLean.Wave56_7Roots

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring

/-!
# Sign changes from consecutive interlacing

Each interval between neighboring grid points contains exactly one root of
the reference polynomial. Factoring the two evaluations shows that the
reference signs differ there. A polynomial that agrees in sign on the grid
has the required distinct roots after the Cayley substitution.
-/

@[expose] public section
namespace KiwiLean.Wave56_7

open Polynomial Finset Set

private def boundedGrid {n : ℕ} (b : Fin n → ℝ) : Fin (n+2) → ℝ :=
  Fin.cons (-1) (Fin.snoc b 1)

private theorem boundedGrid_cross {n : ℕ} {a : Fin (n+1) → ℝ} {b : Fin n → ℝ}
    (hint : StrictInterlacing a b) (hab : ∀ i, a i ∈ Ioo (-1 : ℝ) 1) :
    ∀ i : Fin (n+1), boundedGrid b i.castSucc < a i ∧ a i < boundedGrid b i.succ := by
  intro i
  constructor
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa [boundedGrid] using (hab 0).1
    · simpa [boundedGrid, Fin.castSucc_succ] using (hint.2 j).2
  · refine Fin.lastCases ?_ (fun (j : Fin n) => ?_) i
    · simpa [boundedGrid] using (hab (Fin.last n)).2
    · simpa [boundedGrid] using (hint.2 j).1

private theorem boundedGrid_mem_Icc {n : ℕ} {a : Fin (n+1) → ℝ} {b : Fin n → ℝ}
    (hint : StrictInterlacing a b) (hab : ∀ i, a i ∈ Ioo (-1 : ℝ) 1) :
    ∀ i, boundedGrid b i ∈ Icc (-1 : ℝ) 1 := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [boundedGrid]
  · refine Fin.lastCases ?_ (fun (k : Fin n) => ?_) j
    · simp [boundedGrid]
    · simpa [boundedGrid] using
        (show b k ∈ Icc (-1 : ℝ) 1 from
          ⟨((hab k.castSucc).1.trans (hint.2 k).1).le,
           ((hint.2 k).2.trans (hab k.succ).2).le⟩)

private theorem nodal_signs {n : ℕ} (a : Fin (n+1) → ℝ) (x : Fin (n+2) → ℝ)
    (hcross : ∀ i : Fin (n+1), x i.castSucc < a i ∧ a i < x i.succ)
    {G : ℝ[X]} {c : ℝ} (hc : 0 < c) (hG : G = C c * Lagrange.nodal univ a)
    (i : Fin (n+1)) : G.eval (x i.castSucc) * G.eval (x i.succ) < 0 := by
  have hx : StrictMono x := Fin.strictMono_iff_lt_succ.mpr
    (fun j => (hcross j).1.trans (hcross j).2)
  let u := x i.castSucc
  let v := x i.succ
  let paired (j : Fin (n+1)) := (u - a j) * (v - a j)
  have hmain : paired i < 0 :=
    mul_neg_of_neg_of_pos (sub_neg.mpr (hcross i).1) (sub_pos.mpr (hcross i).2)
  have hrest (j : Fin (n+1)) (hj : j ∈ (univ : Finset (Fin (n+1))).erase i) : 0 < paired j := by
    rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with hj | hj
    · have hju : a j < u := (hcross j).2.trans_le
        (hx.monotone (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hj)))
      have huv : u < v := (hcross i).1.trans (hcross i).2
      exact mul_pos (sub_pos.mpr hju) (sub_pos.mpr (hju.trans huv))
    · have hvj : v < a j := (hx.monotone
        (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hj))).trans_lt (hcross j).1
      have huv : u < v := (hcross i).1.trans (hcross i).2
      exact mul_pos_of_neg_of_neg (sub_neg.mpr (huv.trans hvj)) (sub_neg.mpr hvj)
  have hprod : (∏ j, paired j) < 0 := by
    rw [← mul_prod_erase univ paired (mem_univ i)]
    exact mul_neg_of_neg_of_pos hmain (prod_pos hrest)
  calc
    G.eval u * G.eval v = (c*c) * (∏ j, paired j) := by
      rw [hG, eval_mul, eval_C, Lagrange.eval_nodal, eval_mul, eval_C, Lagrange.eval_nodal]
      dsimp only [paired]
      rw [prod_mul_distrib]
      ring
    _ < 0 := mul_neg_of_pos_of_neg (mul_pos hc hc) hprod

private theorem opposite_of_agree {a b c d : ℝ} (hac : 0 < a*c) (hbd : 0 < b*d)
    (hcd : c*d < 0) : a*b < 0 := by
  have h : (a*b)*(c*d) = (a*c)*(b*d) := by ring
  have hp : 0 < (a*b)*(c*d) := h.symm ▸ mul_pos hac hbd
  rcases mul_pos_iff.mp hp with ⟨_, hpos⟩ | ⟨hneg, _⟩
  · exact (lt_asymm hpos hcd).elim
  · exact hneg

/-- A polynomial whose transformed evaluations agree in sign with the
interlacing reference polynomial has all its roots simple and negative. -/
theorem distinct_negative_roots_of_interlaced_cayley {n : ℕ}
    {a : Fin (n+1) → ℝ} {b : Fin n → ℝ} {p F G : ℝ[X]} {c : ℝ}
    (hint : StrictInterlacing a b) (hab : ∀ i, a i ∈ Ioo (-1 : ℝ) 1)
    (hc : 0 < c) (hG : G = C c * Lagrange.nodal univ a)
    (hl : 0 < F.eval (-1) * G.eval (-1)) (hr : 0 < F.eval 1 * G.eval 1)
    (hi : ∀ i, 0 < F.eval (b i) * G.eval (b i))
    (hP : p ≠ 0) (hDegree : p.natDegree ≤ n+1)
    (hCayley : ∀ z ∈ Ioo (-1 : ℝ) 1, F.eval z = 0 → p.eval (cayleyValue z) = 0) :
    DistinctNegativeRoots p (n+1) := by
  have hcross := boundedGrid_cross hint hab
  have hx : StrictMono (boundedGrid b) := Fin.strictMono_iff_lt_succ.mpr
    (fun j => (hcross j).1.trans (hcross j).2)
  have hsign (i : Fin (n+2)) : 0 < F.eval (boundedGrid b i) * G.eval (boundedGrid b i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [boundedGrid] using hl
    · refine Fin.lastCases ?_ (fun (k : Fin n) => ?_) j
      · simpa [boundedGrid] using hr
      · simpa [boundedGrid] using hi k
  refine distinct_negative_roots_of_cayley_root_transport hP hDegree (boundedGrid b)
    hx (boundedGrid_mem_Icc hint hab) (fun i => ?_) hCayley
  exact opposite_of_agree (hsign i.castSucc) (hsign i.succ) (nodal_signs a _ hcross hc hG i)

#print axioms distinct_negative_roots_of_interlaced_cayley

end KiwiLean.Wave56_7
