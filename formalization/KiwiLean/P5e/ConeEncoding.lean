import KiwiLean.P5e.ConeSafe
import KiwiLean.P5e.ConeTarget
import Mathlib.Tactic.FinCases

/-! Translate by minus the diagonal unit vector, rotate by 3π/4, and
normalize the resulting complex coordinate by a deterministic H. -/
namespace KiwiLean.P5e.Wedge
open KiwiLean.P5d Pieces
noncomputable section

def encode (H : ℝ) (y : VectorD 2) : ℂ :=
  ⟨(-(y 0-1)-(y 1-1))/H, ((y 0-1)-(y 1-1))/H⟩

theorem margin_encode {H : ℝ} (h : 0 < H) (y : VectorD 2) :
    margin (encode H y) = -2 * min (y 0-1) (y 1-1) / H := by
  simp only [margin,encode,abs_div,abs_of_pos h]
  rcases le_total (y 0-1) (y 1-1) with he|he
  · rw [min_eq_left he,abs_of_nonpos (sub_nonpos.mpr he)]
    ring
  · rw [min_eq_right he,abs_of_nonneg (sub_nonneg.mpr he)]
    ring

theorem margin_iff {H : ℝ} (h : 0 < H) (y : VectorD 2) :
    0 < margin (encode H y) ↔ ¬ (1 : VectorD 2) ≤ y := by
  rw [margin_encode h,lt_div_iff₀ h,zero_mul]
  have he : (1 : VectorD 2) ≤ y ↔ 1 ≤ y 0 ∧ 1 ≤ y 1 := by
    refine ⟨fun hy ↦ ⟨hy 0,hy 1⟩,fun hy i ↦ ?_⟩
    fin_cases i
    · exact hy.1
    · exact hy.2
  rw [he,show (0:ℝ) < -2 * min (y 0-1) (y 1-1) ↔ min (y 0-1) (y 1-1) < 0 by
    constructor <;> intro hx <;> linarith,min_lt_iff,sub_neg,sub_neg]
  simp only [not_and_or,not_le]

theorem norm_encode {H : ℝ} (h : 0 < H) (y : VectorD 2) :
    ‖axes (y - 1)‖ ≤ H * ‖encode H y‖ := by
  have hr := abs_le.mp (Complex.abs_re_le_norm (encode H y))
  have hi := abs_le.mp (Complex.abs_im_le_norm (encode H y))
  simp only [encode] at hr hi
  have hu := (div_le_iff₀ h).mp hr.2
  have hl := (le_div_iff₀ h).mp hr.1
  have hv := (div_le_iff₀ h).mp hi.2
  have hw := (le_div_iff₀ h).mp hi.1
  simp only [encode]
  change max ‖y 0 - 1‖ ‖y 1 - 1‖ ≤ _
  rw [max_le_iff,Real.norm_eq_abs,Real.norm_eq_abs,abs_le,abs_le]
  constructor <;> constructor <;> linarith only [hu,hl,hv,hw]

theorem landing_margin : ∃ a > 0, ∀ z ∈ landing, a ≤ margin z := by
  by_cases hn : landing.Nonempty
  · obtain ⟨z,hz,hmin⟩ := landing_compact.exists_isMinOn hn
      (show Continuous margin from by unfold margin; fun_prop).continuousOn
    exact ⟨margin z,(v_pos z).mp ((by norm_num : (0:ℝ) < 1/32).trans_le hz.1),
      fun _ h ↦ hmin h⟩
  · exact ⟨1,one_pos,fun z hz ↦ (hn ⟨z,hz⟩).elim⟩

theorem near_of_landing {a R : ℝ} (hr : 0 < R)
    (ha : ∀ z ∈ landing, a ≤ margin z) (y : VectorD 2) (hy : encode (4*R) y ∈ landing) :
    y ∈ near (2*a) R := by
  have hp : 0 < 4*R := by positivity
  have hm := ha _ hy
  rw [margin_encode hp,le_div_iff₀ hp] at hm
  exact ⟨(norm_encode hp y).trans (mul_le_of_le_one_right hp.le hy.2),by linarith only [hm]⟩

#print axioms margin_iff
#print axioms near_of_landing
end
end KiwiLean.P5e.Wedge