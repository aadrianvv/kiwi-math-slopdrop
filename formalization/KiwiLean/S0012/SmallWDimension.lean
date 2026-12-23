import KiwiLean.S0012.SmallWActual
import KiwiLean.S0012.LevelMass
import KiwiLean.S0012.GenerationTests
import KiwiLean.S0012.SpineChargeBundle
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! From the genuine W smoothing law to small positive CDF cutoff and a
summable Hausdorff cover by actual legal small-W descendant cones. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

/-- A strictly positive random W admits a positive cutoff with CDF ≤1/2. -/
theorem weightCDF_small_cutoff (w : Tree→ℝ) (hw : Measurable w) (hWp : ∀ᵐ T ∂gw ν,0<w T) :
    ∃ x₀>0, weightCDF ν w x₀≤1/2 := by
  let A (n : ℕ) := {T : Tree | w T≤1/((n:ℝ)+1)}
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le hw measurable_const
  have hanti : Antitone A := by
    intro i j hij T ht
    have H : 1/((j:ℝ)+1)≤1/((i:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    exact ht.trans H
  have inter : (⋂ n,A n)={T | w T≤0} := by
    ext T
    constructor
    · intro h
      have H : ∀ n : ℕ, w T≤1/((n:ℝ)+1) := fun n=>mem_iInter.mp h n
      exact ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat H
    · intro h
      have h' : w T≤(0:ℝ) := h
      exact mem_iInter.mpr fun n=>h'.trans (by positivity)
  have hz : gw ν {T : Tree|w T≤0}=0 := by
    simpa [ae_iff,not_lt] using hWp
  have H := tendsto_measure_iInter_atTop (μ:=gw ν) (fun n=>(hA n).nullMeasurableSet) hanti ⟨0,measure_ne_top _ _⟩
  rw [inter,hz] at H
  have E := H.eventually (gt_mem_nhds (show (0:ℝ≥0∞)<1/2 by norm_num))
  obtain ⟨n,hn⟩:=E.exists
  refine ⟨1/((n:ℝ)+1),by positivity,?_⟩
  change (gw ν (A n)).toReal≤1/2
  have h := (ENNReal.toReal_le_toReal (measure_ne_top _ _) (by norm_num : (1/2:ℝ≥0∞)≠∞)).mpr hn.le
  simpa using h

/-- True small-W tail at each shrinking exponential scale. -/
theorem actual_smallW_exp (w : Tree→ℝ) (hw : Measurable w) (hWp : ∀ T,0≤w T)
    (hWpos : ∀ᵐ T ∂gw ν,0<w T) (hz : ν {0}=0) (hp1 : ν.real {1}<1)
    (m a : ℝ) (hm : 1<m) (ha : 0<a)
    (hs : ∀ᵐ T ∂gw ν, m*w T=∑ i∈Finset.range (T []),w (forest [] T i)) :
    ∃ c>0, ∀ᶠ n : ℕ in atTop, weightCDF ν w (Real.exp (-a*(n:ℝ)))≤Real.exp (-c*(n:ℝ)) := by
  obtain ⟨x₀,hx,hsmall⟩:=weightCDF_small_cutoff ν w hw hWpos
  exact small_tail_exp (weightCDF ν w) (weightCDF_monotone ν w) m (ν.real {1}) a x₀ hm measureReal_nonneg hp1 ha
    (weightCDF_nonneg ν w) hx hsmall (fun x _=>actual_weightCDF_smoothing ν w hw hWp hz m (zero_lt_one.trans hm) hs x)

/-- The selected legal level vertices having weight at most the cutoff. -/
def smallWeightVertices (T : Tree) (n : ℕ) (w : Tree→ℝ) (x : ℝ) : Finset (LevelVertex T n) :=
  Finset.univ.filter fun v=>w (below T v.val)≤x

theorem smallWeightCard_eq_test (T : Tree) (n : ℕ) (w : Tree→ℝ) (x : ℝ) :
    ((smallWeightVertices T n w x).card:ℝ≥0∞)=generationTest T n ({U|w U≤x}.indicator fun _=>1) := by
  unfold smallWeightVertices generationTest
  rw [← Finset.sum_attach (level T n),← Finset.univ_eq_attach]
  simp [Set.indicator]

theorem expected_smallWeightCard (w : Tree→ℝ) (hw : Measurable w) (x : ℝ) (n : ℕ) :
    ∫⁻ T, ((smallWeightVertices T n w x).card:ℝ≥0∞) ∂gw ν =
      (offspringMean ν)^n * gw ν {T|w T≤x} := by
  simp_rw [smallWeightCard_eq_test]
  rw [generationTest_expected ν n (measurable_const.indicator (measurableSet_le hw measurable_const)),
    lintegral_indicator (measurableSet_le hw measurable_const),lintegral_const,Measure.restrict_apply_univ,one_mul]

#print axioms weightCDF_small_cutoff
#print axioms actual_smallW_exp
#print axioms expected_smallWeightCard
end
end KiwiLean.S0012
