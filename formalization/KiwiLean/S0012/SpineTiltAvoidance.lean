import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! Weighted-path Chernoff proof of exponential avoidance. A contraction
bound of the indicator operator can be combined with a tiny weight on
unrestricted observations, avoiding a separate entropy count. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Exponential avoidance from the actual tilted-count expectation. The
positive output density is chosen explicitly; no lower bound on it is used. -/
theorem tilted_count_avoidance (P : Measure Ω) (count : ℕ→Ω→ℕ)
    (hmeas : ∀ L, Measurable (count L)) (t r : ℝ) (ht : 0<t) (ht1 : t<1) (hr : 0<r) (hr1 : r<1)
    (hExp : ∀ L : ℕ, ∫⁻ ω, ENNReal.ofReal (Real.exp (Real.log t*(count L ω:ℝ))) ∂P ≤
      ENNReal.ofReal (r^L)) :
    ∃ a>0, ∃ c>0, ∀ L : ℕ, P {ω | (count L ω:ℝ)≤a*(L:ℝ)}≤ENNReal.ofReal (Real.exp (-c*(L:ℝ))) := by
  have lt : Real.log t<0 := Real.log_neg ht ht1
  have lr : Real.log r<0 := Real.log_neg hr hr1
  let a := Real.log r/(2*Real.log t)
  let c := -(Real.log r)/2
  have ha : 0<a := div_pos_of_neg_of_neg lr (mul_neg_of_pos_of_neg (by norm_num) lt)
  have hc : 0<c := by dsimp [c]; linarith
  refine ⟨a,ha,c,hc,fun L => ?_⟩
  let f (ω : Ω) := ENNReal.ofReal (Real.exp (Real.log t*(count L ω:ℝ)))
  have hf : Measurable f := by
    have H := (measurable_of_countable (fun k : ℕ => (k:ℝ))).comp (hmeas L)
    exact ((H.const_mul (Real.log t)).exp).ennreal_ofReal
  let ε := ENNReal.ofReal (Real.exp (Real.log t*(a*(L:ℝ))))
  have εpos : 0<ε := by unfold ε; positivity
  have sub : {ω | (count L ω:ℝ)≤a*(L:ℝ)}⊆{ω|ε≤f ω} := by
    intro ω hω
    change ENNReal.ofReal (Real.exp (Real.log t*(a*(L:ℝ))))≤ENNReal.ofReal (Real.exp (Real.log t*(count L ω:ℝ)))
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left hω lt.le
  have H := (measure_mono sub).trans (meas_ge_le_lintegral_div hf.aemeasurable εpos.ne' ENNReal.ofReal_ne_top)
  calc
    _ ≤ (∫⁻ ω,f ω ∂P)/ε := H
    _ ≤ (ENNReal.ofReal (r^L))/ε := ENNReal.div_le_div_right (hExp L) _
    _ = _ := by
      unfold ε
      rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _)]
      rw [← Real.exp_log hr,← Real.exp_nat_mul,← Real.exp_sub]
      congr 2
      dsimp [a,c]
      field_simp [lt.ne']
      ring

#print axioms tilted_count_avoidance
end
end KiwiLean.S0012
