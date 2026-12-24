import KiwiLean.R404.TriangularRectRSWWindow
import KiwiLean.R404.TriangularCircuitRSWInterface

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal Classical

namespace KiwiLean.R404.Triangular

theorem near_window_bias_le_quarter {l : ℕ} (hl : 16 ≤ l) (p : Set.Icc (0:ℝ) 1)
    (h : |(p:ℝ)-1/2| *(l:ℝ) ^ (3/4:ℝ) ≤ 1) :
    (1/4:ℝ) ≤ p.val ∧ (1/4:ℝ) ≤ 1-p.val := by
  have hlr : (16:ℝ) ≤ (l:ℝ) := by exact_mod_cast hl
  have h₄ : (4:ℝ) ≤ (l:ℝ) ^ (3/4:ℝ) := calc
    4 = Real.sqrt (16:ℝ) := by rw [show (16:ℝ) = 4^2 by norm_num,Real.sqrt_sq (by norm_num)]
    _ ≤ Real.sqrt (l:ℝ) := Real.sqrt_le_sqrt hlr
    _ ≤ _ := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hh := (mul_le_mul_of_nonneg_left h₄ (abs_nonneg ((p:ℝ)-1/2))).trans h
  have hh' : |(p:ℝ)-1/2| ≤ 1/4 := by linarith
  constructor <;> linarith [(abs_le.mp hh').1,(abs_le.mp hh').2]

theorem closedShortcutCircuit_quarter_subset_RSW (z : Site) (t : ℕ) :
    closedShortcutCircuit z (t/4) ⊆ closedCircuitRSWEvent z t := by
  rintro ω ⟨C,hC⟩
  refine ⟨C.val,C.property.1,fun v hv => ⟨?_,C.boundary_subset_box hv,hC v hv⟩⟩
  have H := C.boundary_lower hv
  omega

end KiwiLean.R404.Triangular

#print axioms KiwiLean.R404.Triangular.near_window_bias_le_quarter
#print axioms KiwiLean.R404.Triangular.closedShortcutCircuit_quarter_subset_RSW
