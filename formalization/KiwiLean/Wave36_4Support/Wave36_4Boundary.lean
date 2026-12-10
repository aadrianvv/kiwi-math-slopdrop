module

public import KiwiLean.Wave36_4Support.Wave36_4Clocks
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open MeasureTheory Set Real
namespace KiwiLean.Wave36_4

/-- Weak form of boundary flux reversal for an exponential gap.
With old gap g and removal size s, forward intensity has weight
exp(-g) on s<g. The reversed gap h=g-s has the same exponential
density and the reversed birth mark has independent weight exp(-s).
The identity holds against every test of the new gap. -/
theorem reversed_boundary_flux (s : ℝ) (F : ℝ → ℝ) :
    (∫ g in Ioi s, exp (-g) * F (g-s)) =
      exp (-s) * ∫ h in Ioi 0, exp (-h) * F h := by
  let e : ℝ → ℝ := fun h => h+s
  have he : MeasurePreserving e volume volume := measurePreserving_add_right volume s
  have hE : MeasurableEmbedding e :=
    (MeasurableEquiv.addRight s).measurableEmbedding
  have hp : e ⁻¹' Ioi s = Ioi 0 := by
    ext x
    simp [e]
  rw [← he.setIntegral_preimage_emb hE (fun g => exp (-g) * F (g-s)) (Ioi s), hp,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro h _
  change exp (-(h+s)) * F (h+s-s) = exp (-s) * (exp (-h) * F h)
  rw [add_sub_cancel_right,neg_add,exp_add]
  ring

/-- The state-independent reverse birth intensity has total rate one. -/
theorem reversed_boundary_rate :
    (∫ s : ℝ in Ioi 0, exp (-s)) = 1 := by
  simpa using (integral_exp_mul_Ioi (a := -1) (by norm_num) 0)

theorem euler_gompertz_shift :
    (∫ y : ℝ in Ioi 0, exp (-y)/(1+y)) =
      exp 1 * ∫ u : ℝ in Ioi 1, exp (-u)/u := by
  let e : ℝ → ℝ := fun y => y+1
  have he : MeasurePreserving e volume volume := measurePreserving_add_right volume 1
  have hE : MeasurableEmbedding e :=
    (MeasurableEquiv.addRight (1:ℝ)).measurableEmbedding
  have hp : e ⁻¹' (Ioi 1 : Set ℝ) = Ioi 0 := by ext x; simp [e]
  rw [← he.setIntegral_preimage_emb hE (fun u => exp (-u)/u) (Ioi 1), hp,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _
  change exp (-y)/(1+y) = exp 1 * (exp (-(y+1))/(y+1))
  rw [add_comm 1 y, ← mul_div_assoc, ← exp_add]
  congr 2
  ring

#print axioms reversed_boundary_flux
#print axioms euler_gompertz_shift
end KiwiLean.Wave36_4
