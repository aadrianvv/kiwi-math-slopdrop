import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A translation comparison for nonnegative convolution fixed points and
for the differences measuring how far a translate is from an extremum. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set MeasureTheory Real Filter
open scoped ENNReal Topology ComplexConjugate

/-- A kernel whose translates are dominated by scalar multiples of itself. -/
structure PhaseKernel (k : ℝ → ℝ) : Prop where
  pos : ∀ t, 0 < k t
  continuous : Continuous k
  even : ∀ t, k (-t) = k t
  integrable : Integrable k
  mass : (∫ t, k t) = 3/10
  shift : ∀ u, ∃ C : ℝ, 0 < C ∧ ∀ t, k (t - u) ≤ C * k t

def average (k F : ℝ → ℝ) (s : ℝ) := ∫ t, k t * F (s + t)

structure Reproduced (k F : ℝ → ℝ) : Prop where
  int : ∀ s, Integrable (fun t => k t * F (s + t))
  eq : ∀ s, average k F s = F s

namespace Reproduced
variable {k F : ℝ → ℝ}

theorem difference (h : Reproduced k F) (a u : ℝ) :
    Reproduced k (fun s => a * F s - F (s + u)) := by
  have E (s t : ℝ) : k t * (a * F (s + t) - F (s + t + u)) =
      a * (k t * F (s + t)) - k t * F (s + u + t) := by
    rw [add_right_comm s t u]
    ring
  constructor
  · intro s
    simp only [E]
    exact ((h.int s).const_mul a).sub (h.int (s + u))
  · intro s
    simp only [average, E]
    rw [integral_sub ((h.int s).const_mul a) (h.int (s+u)),integral_const_mul,
        ← average, ← average, h.eq, h.eq]

theorem translate (h : Reproduced k F) (fn : ∀ x, 0 ≤ F x)
    {u C : ℝ} (b : ∀ t, k (t-u) ≤ C * k t) (s : ℝ) :
    F (s + u) ≤ C * F s := by
  have H (t : ℝ) : s + u + (t-u) = s + t := by ring
  have J := (h.int (s + u)).comp_sub_right u
  simp only [H] at J
  have E := integral_sub_right_eq_self (fun t => k t * F (s + u + t)) u
    (μ := volume)
  simp only [H] at E
  conv_lhs => rw [← h.eq, average, ← E]
  conv_rhs => rw [← h.eq, average, ← integral_const_mul]
  apply integral_mono J ((h.int s).const_mul C)
  intro t
  simp only [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (b t) (fn _)

theorem positive (h : Reproduced k F) (K : PhaseKernel k)
    (fn : ∀ x, 0 ≤ F x) {s : ℝ} (hs : 0 < F s) (x : ℝ) : 0 < F x := by
  obtain ⟨C,cp,b⟩ := K.shift (s-x)
  have L := h.translate fn b x
  rw [add_sub_cancel] at L
  exact pos_of_mul_pos_right (hs.trans_le L) cp.le

end Reproduced

end KiwiLean.R406
