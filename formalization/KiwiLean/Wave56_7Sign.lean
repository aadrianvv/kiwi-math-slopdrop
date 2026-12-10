module

public import KiwiLean.Wave56_7Cayley
public import KiwiLean.Wave56_7Comparison
public import KiwiLean.Wave56_7Interlace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The sign comparison at nonnegative roots of the separating Eulerian polynomial. -/

@[expose] public section
namespace KiwiLean.Wave56_7

open Finset Polynomial

theorem PairedResidues.sumSquares_mirroredRoots {m : ℝ} (A : PairedResidues m) (r : ℝ) :
    (∑ p ∈ mirroredRoots A.poles A.hasZero, ((r-p)⁻¹)^2) = A.sumSquares r := by
  rw [sum_mirroredRoots _ A.pole_pos]
  simp only [PairedResidues.sumSquares, PairedResidues.pairSquares, sub_zero, sub_neg_eq_add]

/-- At a nonnegative separator in the Cayley interval, the transformed formula
and its highest-degree Eulerian term have the same strict sign. -/
theorem formulaC_eval_mul_eulerC_pos {j : ℕ} (A : PairedResidues ((j : ℝ)+3))
    {c r : ℝ} (hm : 128 ≤ (j : ℝ)+3) (hc : c ≠ 0) (hr : 0 ≤ r) (hr1 : r < 1)
    (hsep : (eulerC (j+3)).eval r = 0) (hroot : r ∉ mirroredRoots A.poles A.hasZero)
    (hP : eulerC (j+2) = C c * Lagrange.nodal (mirroredRoots A.poles A.hasZero) id)
    (hQ : (eulerC (j+1)).eval r / (eulerC (j+2)).eval r = A.ratioQ r)
    (hR : (eulerC j).eval r / (eulerC (j+2)).eval r = A.ratioR r) :
    0 < (formulaC j).eval r * (eulerC (j+4)).eval r := by
  let m : ℝ := (j : ℝ)+3
  let P := eulerC (j+2)
  let q := (eulerC (j+1)).eval r
  let t := (eulerC j).eval r
  let E := (eulerC (j+4)).eval r
  let D := (r^2-1)*P.eval r
  let B := 13/3 + 5*m*r*A.ratioQ r + correctionC m r*A.ratioR r
  have hne : ∀ p ∈ A.poles, r ≠ p := by
    intro p hp hrp
    apply hroot
    rw [hrp]
    exact mem_union_left _ (mem_union_left _ hp)
  have hzero : A.hasZero = true → r ≠ 0 := by
    intro hz hr0
    apply hroot
    simp [mirroredRoots, hz, hr0]
  have hDpos : 0 < 1-r^2 := by
    have hprod : 0 < (1-r)*(1+r) := mul_pos (sub_pos.mpr hr1) (by linarith)
    linarith only [hprod]
  have hPne : P.eval r ≠ 0 := by
    change (eulerC (j+2)).eval r ≠ 0
    rw [hP, eval_mul, eval_C]
    apply mul_ne_zero hc
    exact Lagrange.eval_nodal_not_at_node fun p hp => by
      intro he
      exact hroot (he ▸ hp)
  have hDne : D ≠ 0 := mul_ne_zero (by linarith only [hDpos]) hPne
  have hratio : E/D = (1-r^2)*A.sumSquares r + 2 + 4*r^2/(1-r^2) := by
    rw [← A.sumSquares_mirroredRoots r]
    apply eulerStep_ratio _ c r hc hroot hDpos.ne' P _ hsep
    simpa only [Lagrange.nodal_eq, id_eq] using hP
  have hcmp : B < E/D := by
    rw [hratio]
    exact paired_comparison A hm hr hr1 hne hzero
  have hEpos : 0 < E/D := by
    rw [hratio]
    have hS := A.sumSquares_lower hr hr1.le hne hzero
    have hSnonneg : 0 ≤ A.sumSquares r := by linarith only [hS, hm]
    have hfirst := mul_nonneg hDpos.le hSnonneg
    have hlast : 0 ≤ 4*r^2/(1-r^2) := by positivity
    linarith only [hfirst, hlast]
  have hF : (formulaC j).eval r = E - D*B := by
    change q/P.eval r = A.ratioQ r at hQ
    change t/P.eval r = A.ratioR r at hR
    have hQ' := (div_eq_iff hPne).mp hQ
    have hR' := (div_eq_iff hPne).mp hR
    simp only [formulaC, eval_sub, eval_add, eval_mul, eval_pow, eval_one, eval_X, eval_C]
    change E - (r^2-1)*(13/3*P.eval r + 5*m*r*q + correctionC m r*t) = E-D*B
    rw [hQ', hR']
    dsimp only [D, B]
    ring
  have hFpos : 0 < (formulaC j).eval r/D := by
    rw [hF, sub_div, mul_comm D B, mul_div_cancel_right₀ _ hDne]
    exact sub_pos.mpr hcmp
  have hproduct := mul_pos hFpos hEpos
  rw [div_mul_div_comm] at hproduct
  exact (div_pos_iff_of_pos_right (by simpa only [pow_two] using sq_pos_of_ne_zero hDne)).mp hproduct

end KiwiLean.Wave56_7

#print axioms KiwiLean.Wave56_7.PairedResidues.sumSquares_mirroredRoots
#print axioms KiwiLean.Wave56_7.formulaC_eval_mul_eulerC_pos
