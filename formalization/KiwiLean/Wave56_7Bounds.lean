module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The three scalar estimates comparing the Cayley transform to the Eulerian recurrence. -/

@[expose] public section

namespace KiwiLean.Wave56_7

/-- The coefficient of the two-step Eulerian ratio after the Cayley transform. -/
noncomputable def correctionC (m r : ℝ) : ℝ := (3 * m^2 - 4) * r^2 - m^2 + 8/3

private theorem inner_correction_bound {m r : ℝ} (hm : 128 ≤ m) (hr2 : r^2 ≤ 1/2) :
    |correctionC m r| / (2*m*(m-1)) ≤ 1 - r^2 - 49/200 := by
  have hm0 : 0 < m := by linarith
  have hm1 : 0 < m - 1 := by linarith
  have hD : 0 < 2*m*(m-1) := by positivity
  have hratio : m^2 ≤ (101/200) * (2*m*(m-1)) := by
    have h := mul_le_mul_of_nonneg_left
      (show m ≤ (101/100)*(m-1) by linarith) hm0.le
    nlinarith
  have hoffset : (8/3 : ℝ) ≤ (1/1000) * (2*m*(m-1)) := by
    have h := mul_le_mul (show (128 : ℝ) ≤ m from hm)
      (show (127 : ℝ) ≤ m - 1 by linarith) (by norm_num) hm0.le
    nlinarith
  have hsym : |correctionC m r| ≤ m^2 * |3*r^2 - 1| + 8/3 := by
    rw [show correctionC m r = m^2*(3*r^2-1)+(8/3-4*r^2) by unfold correctionC; ring]
    calc
      _ ≤ |m^2 * (3*r^2-1)| + |8/3-4*r^2| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg m)]
        apply add_le_add_right
        rw [abs_of_nonneg (by linarith : 0 ≤ 8/3-4*r^2)]
        linarith [sq_nonneg r]
  have hlinear : (101/200) * |3*r^2-1| + 1/1000 ≤ 1-r^2-49/200 := by
    by_cases h : 0 ≤ 3*r^2-1
    · rw [abs_of_nonneg h]
      linarith
    · rw [abs_of_nonpos (le_of_not_ge h)]
      linarith [sq_nonneg r]
  apply (div_le_iff₀ hD).mpr
  calc
    _ ≤ m^2 * |3*r^2 - 1| + 8/3 := hsym
    _ ≤ (101/200) * (2*m*(m-1)) * |3*r^2-1| + (1/1000)*(2*m*(m-1)) :=
      add_le_add (mul_le_mul_of_nonneg_right hratio (abs_nonneg _)) hoffset
    _ = ((101/200) * |3*r^2-1| + 1/1000)*(2*m*(m-1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hlinear hD.le

/-- In the inner range the reciprocal-square sum beats both ratio contributions. -/
theorem inner_comparison {m r S qR rR : ℝ}
    (hm : 128 ≤ m) (_hr : 0 ≤ r) (hr2 : r^2 ≤ 1/2) (hS : m - 1 ≤ S)
    (hQ : qR ≤ (5/2)*Real.sqrt S) (hR : |rR| ≤ S/(2*m*(m-1))) :
    13/3 + qR + correctionC m r * rR < (1-r^2)*S + 2 + 4*r^2/(1-r^2) := by
  have hm0 : 0 < m := by linarith
  have hS0 : 0 ≤ S := by linarith
  have hD0 : 0 < 1-r^2 := by linarith
  have hterm : 0 ≤ 4*r^2/(1-r^2) := by positivity
  have hRs : correctionC m r*rR ≤ (1-r^2-49/200)*S := by
    calc
      _ ≤ |correctionC m r * rR| := le_abs_self _
      _ = |correctionC m r| * |rR| := abs_mul _ _
      _ ≤ |correctionC m r| * (S/(2*m*(m-1))) :=
        mul_le_mul_of_nonneg_left hR (abs_nonneg _)
      _ = (|correctionC m r|/(2*m*(m-1)))*S := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (inner_correction_bound hm hr2) hS0
  have hsqrt : (56/5 : ℝ) ≤ Real.sqrt S := by
    apply (Real.le_sqrt (by norm_num) hS0).mpr
    linarith
  have hquad : 7/3 < (49/200)*S - (5/2)*Real.sqrt S := by
    have hfac := mul_nonneg (sub_nonneg.mpr hsqrt)
      (show 0 ≤ (49/200)*(Real.sqrt S+56/5)-5/2 by linarith)
    nlinarith [Real.sq_sqrt hS0]
  linarith

/-- In the outer range the two-step Eulerian coefficient is positive with a quadratic bound. -/
theorem correctionC_outer {m r : ℝ} (hm : 128 ≤ m) (hr : 0 ≤ r)
    (hr2 : 1/2 ≤ r^2) (hrlt : r < 1) :
    0 < correctionC m r ∧ correctionC m r ≤ 2*m^2*r^2 := by
  have hmSq : 4 ≤ m^2 := by nlinarith
  have hrSq : r^2 ≤ 1 := by nlinarith
  constructor
  · have h := mul_nonneg (show 0 ≤ 3*m^2-4 by linarith) (sub_nonneg.mpr hr2)
    unfold correctionC
    nlinarith
  · have h := mul_nonneg (sub_nonneg.mpr hmSq) (sub_nonneg.mpr hrSq)
    unfold correctionC
    nlinarith

private theorem outer_rest {D m r : ℝ} (hD : 0 < D) (hm : 128 ≤ m) (hr2 : 1/2 ≤ r^2) :
    10 ≤ D*(m-3)+(2/5)*r^2/D := by
  have hs := mul_nonneg (sq_nonneg D) (show 0 ≤ m-128 by linarith)
  have hb : 10*D ≤ D*(m-3)*D+(2/5)*r^2 := by
    nlinarith [sq_nonneg (25*D-1)]
  have hd := (le_div_iff₀ hD).mpr hb
  convert hd using 1
  field_simp

/-- The outer comparison when there is no positive pole below the evaluation point. -/
theorem outer_comparison_empty {m r S qR rR : ℝ}
    (hm : 128 ≤ m) (hr : 0 ≤ r) (hr2 : 1/2 ≤ r^2) (hrlt : r < 1) (hS : m-1 ≤ S)
    (hQ : qR ≤ 5) (hR : rR ≤ 0) :
    13/3 + qR + correctionC m r * rR < (1-r^2)*S + 2+4*r^2/(1-r^2) := by
  have hD : 0 < 1-r^2 := by nlinarith
  have hR' := mul_nonpos_of_nonneg_of_nonpos (correctionC_outer hm hr hr2 hrlt).1.le hR
  have hs := mul_le_mul_of_nonneg_left (show m-3 ≤ S by linarith) hD.le
  have hterm : (2/5)*r^2/(1-r^2) ≤ 4*r^2/(1-r^2) := by
    apply (div_le_div_iff_of_pos_right hD).mpr
    nlinarith [sq_nonneg r]
  linarith [outer_rest hD hm hr2]

private theorem outer_first {D r δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) :
    (18/5)*(r/δ) ≤ (9/10)*D/δ^2+(18/5)*r^2/D := by
  have he : (18/5)*(r/δ)*D ≤ (9/10)*(D/δ)^2+(18/5)*r^2 := by
    rw [show (18/5)*(r/δ)*D = (18/5)*r*(D/δ) by ring]
    nlinarith [sq_nonneg (D/δ-2*r)]
  have hd := (le_div_iff₀ hD).mpr he
  convert hd using 1
  field_simp

/-- The outer comparison when the nearest positive pole below the evaluation point gives
an extra reciprocal-square term. -/
theorem outer_comparison_nonempty {m r S qR rR δ : ℝ}
    (hm : 128 ≤ m) (hr : 0 ≤ r) (hr2 : 1/2 ≤ r^2) (hrlt : r < 1)
    (hδ : 0 < δ) (hδr : δ ≤ r) (hS : 1/δ^2 + m - 3 ≤ S)
    (hQ : qR ≤ (5/2)*(r/δ+1)) (hR : correctionC m r*rR ≤ m/(m-1)*(r/δ+1)) :
    13/3 + qR + correctionC m r * rR < (1-r^2)*S + 2+4*r^2/(1-r^2) := by
  let D := 1-r^2
  have hD : 0 < D := by dsimp [D]; nlinarith
  have hm1 : 0 < m-1 := by linarith
  have hmratio : m/(m-1) ≤ 11/10 := by
    apply (div_le_iff₀ hm1).mpr
    linarith
  have hδr' : 1 ≤ r/δ := by
    apply (le_div_iff₀ hδ).mpr
    simpa using hδr
  have hRs := hR.trans (mul_le_mul_of_nonneg_right hmratio (by linarith : 0 ≤ r/δ+1))
  have hsplit : D/δ^2+D*(m-3) ≤ D*S := by
    have hs := mul_le_mul_of_nonneg_left hS hD.le
    convert hs using 1
    ring
  have hsub : (9/10)*D/δ^2 ≤ D/δ^2 := by
    apply (div_le_div_iff_of_pos_right (sq_pos_of_pos hδ)).mpr
    linarith
  change 13/3 + qR + correctionC m r * rR < D*S + 2+4*r^2/D
  have hbudget : (18/5)*(r/δ)+10 ≤ D*S+4*r^2/D := by
    calc
      _ ≤ ((9/10)*D/δ^2+(18/5)*r^2/D)+(D*(m-3)+(2/5)*r^2/D) :=
        add_le_add (outer_first hD hδ) (outer_rest hD hm hr2)
      _ = ((9/10)*D/δ^2+D*(m-3))+4*r^2/D := by ring
      _ ≤ _ := add_le_add ((add_le_add hsub le_rfl).trans hsplit) le_rfl
  have hcombined : qR+correctionC m r*rR ≤ (18/5)*(r/δ+1) := by
    calc
      _ ≤ (5/2)*(r/δ+1)+(11/10)*(r/δ+1) := add_le_add hQ hRs
      _ = _ := by ring
  linarith only [hbudget, hcombined]

#print axioms inner_comparison
#print axioms correctionC_outer
#print axioms outer_comparison_empty
#print axioms outer_comparison_nonempty

end KiwiLean.Wave56_7
