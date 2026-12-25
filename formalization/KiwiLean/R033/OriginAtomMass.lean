import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
/-! One-sided shrinking positive mass does not see a possible atom at the
origin. Necessary for strict real-root avoidance with discrete inputs. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set MeasureTheory Filter Real
open scoped ENNReal Topology
theorem tiny_positive_atom_free (ν:Measure ℝ)[IsFiniteMeasure ν]:
    Tendsto (fun n:ℕ=>ν.real (Ioc 0 (1/((n:ℝ)+1)))) atTop (𝓝 0):=by
  let t:=fun n:ℕ=>1/((n:ℝ)+1)
  have lim:Tendsto t atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have mono:Antitone t:=by
    intro m n hm;apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add_left (show (m:ℝ)≤(n:ℝ) by exact_mod_cast hm) 1
  have E:(⋂n:ℕ,Ioc 0 (t n))=∅:=by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x h
    have m:=mem_iInter.mp h
    have hx:0<x:=(m 0).1
    have le:x≤0:=ge_of_tendsto' lim (fun n=>(m n).2)
    exact (not_lt_of_ge le) hx
  have z:=tendsto_measure_iInter_atTop (μ:=ν) (s:=fun n:ℕ=>Ioc 0 (t n))
    (fun _=>measurableSet_Ioc.nullMeasurableSet) (fun _ _ h=>Ioc_subset_Ioc_right (mono h)) ⟨0,measure_ne_top _ _⟩
  rw [E,measure_empty] at z
  exact (ENNReal.tendsto_toReal_zero_iff (fun _=>measure_ne_top _ _)).mpr z
#print axioms tiny_positive_atom_free
end KiwiLean.R033
