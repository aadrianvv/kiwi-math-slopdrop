module

public import KiwiLean.Wave56_7Alignment
public import KiwiLean.Wave56_7Gaps
public import KiwiLean.Wave56_7Sign
public import KiwiLean.Wave56_7Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Root count above the finite cutoff from the Eulerian separating roots. -/

@[expose] public section
namespace KiwiLean.Wave56_7
open Polynomial Finset Set

theorem large_roots_from_eulerian_data {j : ℕ} (hj : 125 ≤ j)
    {a : Fin (j+4) → ℝ} {b : Fin (j+3) → ℝ}
    (hint : StrictInterlacing a b) (ha : ∀ i, a i ∈ Ioo (-1:ℝ) 1)
    (hb : ∀ i, (eulerC (j+3)).eval (b i) = 0)
    {c : ℝ} (hc : 0 < c) (hG : eulerC (j+4) = C c * Lagrange.nodal univ a)
    (A : PairedResidues ((j:ℝ)+3)) {u : ℝ} (hu : u ≠ 0)
    (hP : eulerC (j+2) = C u * Lagrange.nodal (mirroredRoots A.poles A.hasZero) id)
    (hdata : ∀ r : ℝ, (eulerC (j+3)).eval r = 0 →
      r ∉ mirroredRoots A.poles A.hasZero ∧
        (eulerC (j+1)).eval r / (eulerC (j+2)).eval r = A.ratioQ r ∧
        (eulerC j).eval r / (eulerC (j+2)).eval r = A.ratioR r) :
    DistinctNegativeRoots (west6Poly (j+5)) (j+4) := by
  have hpos (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (hz : (eulerC (j+3)).eval r = 0) :
      0 < (formulaC j).eval r * (eulerC (j+4)).eval r := by
    obtain ⟨ho,hq,hR⟩ := hdata r hz
    have hm : (128:ℝ) ≤ (j:ℝ)+3 := by exact_mod_cast (show 128 ≤ j+3 by omega)
    exact formulaC_eval_mul_eulerC_pos A hm hu hr hr1 hz ho hP hq hR
  have ht (i : Fin (j+3)) := hint.2 i
  have hi (i : Fin (j+3)) : 0 < (formulaC j).eval (b i) * (eulerC (j+4)).eval (b i) := by
    by_cases h : 0 ≤ b i
    · exact hpos _ h ((ht i).2.trans (ha i.succ).2) (hb i)
    · have hz : (eulerC (j+3)).eval (-(b i)) = 0 := by rw [eulerC_eval_neg, hb, mul_zero]
      have hs := hpos _ (by linarith : 0 ≤ -(b i))
        (by linarith [(ha i.castSucc).1,(ht i).1] : -(b i) < 1) hz
      rw [formulaC_eval_neg, eulerC_eval_neg, mul_mul_mul_comm, ← mul_pow] at hs
      norm_num at hs
      exact hs
  have he (r : ℝ) (hr : 1+r ≠ 0) := formulaC_eval j hr
  have hw := formulaOrd_eq_west6 (j := j) (by omega)
  refine distinct_negative_roots_of_interlaced_cayley hint ha hc hG (F := formulaC j) ?_ ?_ hi ?_ ?_ ?_
  · simp only [formulaC_eval_neg_one, eulerC_eval_neg_one]
    exact mul_self_pos.mpr (pow_ne_zero _ (by norm_num))
  · simp only [formulaC_eval_one, eulerC_eval_one]
    positivity
  · intro hzero
    have hx := he 1 (by norm_num)
    rw [hw,hzero,eval_zero,mul_zero,formulaC_eval_one] at hx
    exact (ne_of_gt (by positivity : 0 < (6:ℝ)*2^(j+4))) hx
  · exact west6Poly_natDegree_le (by omega)
  · intro z hz heval
    have hne : 1+z ≠ 0 := by linarith [hz.1]
    have h := he z hne
    rw [heval, mul_zero,hw] at h
    rw [cayleyValue,add_comm z]
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hne)

#print axioms large_roots_from_eulerian_data
end KiwiLean.Wave56_7
