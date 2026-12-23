import KiwiLean.S0012.SpinePathSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The finite product of the actual limit-uniform split ratios is exactly
the true descendant weight divided by m^depth and root W. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

theorem spine_path_mass_telescopes (w : Tree→ℝ) (m : ℝ) (hm : 0<m) (T : Tree)
    (hWp : ∀ v,Legal T v→0<w (below T v)) (v : Address) (hv : Legal T v) :
    spinePathMass w (ENNReal.ofReal m) T v =
      ENNReal.ofReal (w (below T v)/(m^v.length*w T)) := by
  induction v generalizing T with
  | nil =>
    have h := hWp [] (legal_nil T)
    simp only [below_nil] at h
    simp [spinePathMass,h.ne']
  | cons i v ih =>
    have hl := (legal_cons T i v).mp hv
    have root : 0<w T := by simpa using hWp [] (legal_nil T)
    have child : 0<w (below T [i]) := hWp [i] ((legal_cons T i []).mpr ⟨hl.1,trivial⟩)
    have hchild (u : Address) (hu : Legal (below T [i]) u) : 0<w (below (below T [i]) u) := by
      rw [below_below]
      exact hWp _ ((legal_append T [i] u).mpr ⟨(legal_cons T i []).mpr ⟨hl.1,trivial⟩,hu⟩)
    rw [spinePathMass,ih (below T [i]) hchild hl.2]
    rw [←ENNReal.ofReal_mul hm.le,←ENNReal.ofReal_div_of_pos (mul_pos hm root),
      ←ENNReal.ofReal_mul (div_nonneg child.le (mul_nonneg hm.le root.le)),List.length_cons,below_below]
    congr 1
    rw [pow_succ]
    field_simp [hm.ne',root.ne',child.ne',pow_ne_zero _ hm.ne']
    rfl

#print axioms spine_path_mass_telescopes
end
end KiwiLean.S0012
