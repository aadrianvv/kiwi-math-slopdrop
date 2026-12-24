import KiwiLean.R007.FreshLeftSeed
import Mathlib.MeasureTheory.Measure.Continuity
/-! A common residual shift in every left lower-cut barrier costs a
multiplicative e^ε, NOT an additive O(ε) error. This remains true under
arbitrary reweighting of the rest of the environment. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.FreshSeed
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

theorem shifted_seed_relative {x y e:ℝ} (he:0≤e) (H:y≤x+e) :
    exp (-e)*exp (-max x 0)≤exp (-max y 0) := by
  have h : max y 0≤max x 0+e := max_le (H.trans (add_le_add (le_max_left _ _) le_rfl))
    (add_nonneg (le_max_right _ _) he)
  rw [←exp_add];exact exp_le_exp.mpr (by linarith)

theorem finite_seed_relative {Ω ι:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (s:Finset ι) (h:s.Nonempty) (Y Z:ι→Ω→ℝ) (my:∀i∈s,Measurable (Y i)) (mz:∀i∈s,Measurable (Z i))
    {e:ℝ} (he:0≤e) (dom:∀i∈s,∀w,Z i w≤Y i w+e) :
    ENNReal.ofReal (exp (-e))*(μ.prod (expMeasure 1)) {z|∀i∈s,Y i z.1≤z.2} ≤
       (μ.prod (expMeasure 1)) {z|∀i∈s,Z i z.1≤z.2} := by
  rw [reserved_cuts_integral μ s h Y my,reserved_cuts_integral μ s h Z mz,
    ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono;intro w
  change ENNReal.ofReal (exp (-e))*ENNReal.ofReal (exp (-max ((s.sup' h Y) w) 0)) ≤ ENNReal.ofReal (exp (-max ((s.sup' h Z) w) 0))
  rw [←ENNReal.ofReal_mul (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal (shifted_seed_relative he ?_)
  rw [Finset.sup'_apply,Finset.sup'_apply,Finset.sup'_le_iff]
  intro i hi
  exact (dom i hi w).trans (add_le_add (Finset.le_sup' (fun j=>Y j w) hi) le_rfl)
#print axioms finite_seed_relative
end KiwiLean.R007.FreshSeed
