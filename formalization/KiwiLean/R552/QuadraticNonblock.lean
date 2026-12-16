import KiwiLean.R552.QuadraticTrace
import KiwiLean.R552.Witnesses

/-! Any non-reference regular graph has a nonzero local codegree deficit.
This makes the low-activity estimate uniform even when the degree is bounded. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R552
open Finset
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem nonblock_deficit_lower {q d : ℕ} (hd : 0 < d)
    (hn : Fintype.card V = 2*q*d) (hr : G.IsRegularOfDegree d)
    (hg : ¬ IsBlockUnion G q d) :
    2 ≤ d ∧ (d:ℝ)-1 ≤ Switch.deficit G d := by
  classical
  have H : ¬ KiwiLean.R549.BalancedBipartiteBlocks G d := fun h =>
    hg (isBlockUnion_of_balancedBlocks hd hn h)
  obtain ⟨a,ha⟩ : ∃ a : V, ¬∃ S T : Finset V, a∈S ∧ KiwiLean.R549.BipartiteBlock G d S T := by
    exact not_forall.mp H
  obtain ⟨w,hj,hjd⟩ := exists_moderate_overlap hd hr ha
  have hd2 : 2 ≤ d := by omega
  refine ⟨hd2,?_⟩
  let j := Switch.common G a w
  have hj₁ : 1 ≤ j := by
    unfold j Switch.common
    exact_mod_cast hj
  have hdf₁ : 1 ≤ (d:ℝ)-j := by
    have H' : (j:ℝ) + 1 ≤ d := by
      unfold j Switch.common
      exact_mod_cast hjd
    linarith
  have hprod : (d:ℝ)-1 ≤ j*((d:ℝ)-j) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hj₁) (sub_nonneg.mpr hdf₁)]
  have hw : j*((d:ℝ)-j) ≤ Switch.deficitAt G d a :=
    single_le_sum (f := fun b => Switch.common G a b*((d:ℝ)-Switch.common G a b))
      (fun b _ => mul_nonneg (Switch.common_nonneg G a b)
        (sub_nonneg.mpr (Switch.common_le G hr a b))) (mem_univ w)
  have hsum : Switch.deficitAt G d a ≤ Switch.deficit G d := by
    unfold Switch.deficit
    exact single_le_sum (fun b _ => Switch.deficitAt_nonneg G hr b) (mem_univ a)
  exact hprod.trans (hw.trans hsum)

theorem lowTrace_of_nonblock {q d : ℕ} (hd : 0 < d)
    (hn : Fintype.card V = 2*q*d) (hr : G.IsRegularOfDegree d)
    (hg : ¬ IsBlockUnion G q d) {x : ℝ} (hx : 1/(6*(d:ℝ)) ≤ x) :
    (1/(d:ℝ))^3 +
       (Switch.deficit G d / (d:ℝ)^4 + Switch.triangles G / (d:ℝ)^3) ≤
      129600000 * logDiscrepancy G q d x := by
  have hdp : 0 < (d:ℝ) := by exact_mod_cast hd
  obtain ⟨hd2,hdef⟩ := nonblock_deficit_lower G hd hn hr hg
  have hsmall : (1/(d:ℝ))^3 ≤ 2*(Switch.deficit G d / (d:ℝ)^4) := by
    have hd2' : (2:ℝ) ≤ d := by exact_mod_cast hd2
    have Hp : (d:ℝ) ≤ 2*Switch.deficit G d := by linarith
    have hh := div_le_div_of_nonneg_right Hp (show 0 ≤ (d:ℝ)^4 by positivity)
    have hL : (1/(d:ℝ))^3 = (d:ℝ)/(d:ℝ)^4 := by field_simp
    rw [hL,←mul_div_assoc]
    exact hh
  have htri : 0 ≤ Switch.triangles G/(d:ℝ)^3 :=
    div_nonneg (Switch.triangles_nonneg G) (by positivity)
  have H := codegree_discrepancy_bridge G hd hn hr hx
  linarith

#print axioms lowTrace_of_nonblock
end KiwiLean.R552
