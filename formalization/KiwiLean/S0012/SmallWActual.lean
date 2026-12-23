import KiwiLean.S0012.Branching
import KiwiLean.S0012.SmallWForest
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-! True small-W tail recursion for the leafless GW smoothing identity.
Only two independent child weights are needed on the N≥2 event. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

def weightCDF (w : Tree→ℝ) (x : ℝ) : ℝ := (gw ν).real {T|w T≤x}

theorem weightCDF_monotone (w : Tree→ℝ) : Monotone (weightCDF ν w) := by
  intro x y h
  exact measureReal_mono (fun _ hx=>hx.trans h)

theorem weightCDF_nonneg (w : Tree→ℝ) (x : ℝ) : 0≤weightCDF ν w x := measureReal_nonneg

/-- The actual weight distribution obeys the strict small-tail smoothing
inequality, for any measurable everywhere nonnegative version of W. -/
theorem actual_weightCDF_smoothing (w : Tree→ℝ) (hw : Measurable w) (hWp : ∀ T,0≤w T)
    (hz : ν {0}=0) (m : ℝ) (hm : 0<m)
    (hs : ∀ᵐ T ∂gw ν, m*w T=∑ i∈Finset.range (T []),w (forest [] T i)) (x : ℝ) :
    weightCDF ν w x≤ν.real {1}*weightCDF ν w (m*x)+(1-ν.real {1})*(weightCDF ν w (m*x))^2 := by
  let P := gw ν
  let Xlaw := Measure.infinitePi (fun _ : ℕ=>P)
  let A (y : ℝ) := {T:Tree|w T≤y}
  let F := P (A (m*x))
  let prob (k : ℕ) : ℝ≥0∞ := Xlaw (childSumEvent w k (m*x))
  let g (k : ℕ) (X : ℕ→Tree) : ℝ≥0∞ := (childSumEvent w k (m*x)).indicator (fun _=>1) X
  have hC (k : ℕ) : MeasurableSet (childSumEvent w k (m*x)) := measurable_childSumEvent w hw k _
  have hg (k : ℕ) : Measurable (g k) := measurable_const.indicator (hC k)
  have e : P (A x)=∑' k : ℕ,ν {k}*prob k := by
    have H := offspring_and_forest ν g hg
    have hleft : ∫⁻ T,g (T []) (forest [] T) ∂P=P (A x) := by
      have E : ∀ᵐ T ∂P,g (T []) (forest [] T)= (A x).indicator (fun _=>1) T := by
        filter_upwards [hs] with T ht
        have iff : (∑ i∈Finset.range (T []),w (forest [] T i)≤m*x) ↔ w T≤x := by rw [←ht]; exact (mul_le_mul_iff_right₀ hm)
        simp [g,childSumEvent,A,Set.indicator,iff]
      rw [lintegral_congr_ae E,lintegral_indicator (measurableSet_le hw measurable_const),lintegral_const,Measure.restrict_apply_univ,one_mul]
    have hright (k : ℕ) : ∫⁻ X,g k X ∂Xlaw=prob k := by
      unfold g prob
      rw [lintegral_indicator (hC k),lintegral_const,Measure.restrict_apply_univ,one_mul]
    rw [hleft] at H
    exact H.trans (tsum_congr fun k=>by rw [hright])
  let f (k : ℕ) := if k=1 then F else F^2
  have hbound : ∑' k : ℕ,ν {k}*prob k ≤ ∑' k : ℕ,ν {k}*f k := by
    apply ENNReal.tsum_le_tsum
    intro k
    by_cases h0 : k=0
    · subst k; simp [hz]
    by_cases h1 : k=1
    · subst k; rw [show prob 1=F from childSumEvent_one P w hw _]; simp [f]
    · have h2 : 2≤k := by omega
      exact mul_le_mul_right (show prob k≤f k from by simpa [f,h1,F,A,prob,Xlaw] using childSumEvent_ge_two P w hw hWp k h2 (m*x)) _
  have ht : ∑' k : ℕ,ν {k}*f k = ν {1}*F + (1-ν {1})*F^2 := by
    have e : (∑' k : ℕ,ν {k}*f k) = ∫⁻ k, f k ∂ν := by
      rw [lintegral_countable']; exact tsum_congr fun k=>mul_comm _ _
    rw [e]
    have ef : f = fun k=>({1}:Set ℕ).indicator (fun _=>F) k + ({1}:Set ℕ)ᶜ.indicator (fun _=>F^2) k := by
      funext k; by_cases h : k=1 <;> simp [f,h,Set.indicator]
    rw [ef,lintegral_add_left (measurable_const.indicator (measurableSet_singleton _)),
      lintegral_indicator (measurableSet_singleton _),lintegral_indicator (measurableSet_singleton _).compl,
      lintegral_const,Measure.restrict_apply_univ,lintegral_const,Measure.restrict_apply_univ,
      measure_compl (measurableSet_singleton 1) (measure_ne_top ν _),measure_univ,mul_comm F,mul_comm (F^2)]
  have H := e.le.trans (hbound.trans_eq ht)
  have topF : F≠∞ := measure_ne_top P _
  have topν : ν {1}≠∞ := measure_ne_top ν _
  have topSub : 1-ν {1}≠∞ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have topPow : F^2≠∞ := ENNReal.pow_ne_top topF
  have htSum : ν {1}*F+(1-ν {1})*F^2≠∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top topν topF,ENNReal.mul_ne_top topSub topPow⟩
  have Hr := (ENNReal.toReal_le_toReal (measure_ne_top P _) htSum).mpr H
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top topν topF) (ENNReal.mul_ne_top topSub topPow),ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le (prob_le_one) ENNReal.one_ne_top,ENNReal.toReal_one] at Hr
  exact Hr

#print axioms weightCDF_monotone
#print axioms actual_weightCDF_smoothing
end
end KiwiLean.S0012
