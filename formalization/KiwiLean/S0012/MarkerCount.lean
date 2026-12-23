import KiwiLean.S0012.Branching
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-! Exact mean count for the truncated branching exploration. At each
generation retain every child of a parent with at most B offspring; at the
terminal generation count vertices of the requested offspring D. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KiwiLean.S0012

def cappedCount (B D : ℕ) : ℕ → Tree → ℕ
  | 0,T => if T [] = D then 1 else 0
  | n+1,T => if T [] ≤ B then ∑ i ∈ Finset.range (T []), cappedCount B D n (forest [] T i) else 0

def cappedAtRoot (B : ℕ) (g : Tree → ℕ) (k : ℕ) (X : ℕ → Tree) : ℕ :=
  if k ≤ B then ∑ i ∈ Finset.range k, g (X i) else 0

theorem measurable_cappedAtRoot (B : ℕ) {g : Tree → ℕ} (hm : Measurable g) (k : ℕ) :
    Measurable (cappedAtRoot B g k) := by
  change Measurable (fun X : ℕ→Tree => if k≤B then ∑ i∈Finset.range k,g (X i) else 0)
  by_cases hk : k≤B
  · simp only [hk,ite_true]
    exact Finset.measurable_fun_sum (Finset.range k) (fun i _ => hm.comp (measurable_pi_apply i))
  · simp only [hk,ite_false]; exact measurable_const

theorem measurable_cappedCount (B D n : ℕ) : Measurable (cappedCount B D n) := by
  induction n with
  | zero =>
    exact measurable_const.ite (measurableSet_eq_fun (measurable_pi_apply []) measurable_const) measurable_const
  | succ n ih =>
    have h : Measurable (fun p : ℕ × (ℕ → Tree) => cappedAtRoot B (cappedCount B D n) p.1 p.2) := measurable_from_prod_countable_right (fun k => measurable_cappedAtRoot B ih k)
    exact h.comp ((measurable_pi_apply []).prodMk (measurable_forest []))

def cappedMean (ν : Measure ℕ) (B : ℕ) : ℝ≥0∞ :=
  ∑' k : ℕ, ν {k} * (if k ≤ B then (k:ℝ≥0∞) else 0)

theorem cappedCount_mean (ν : Measure ℕ) [IsProbabilityMeasure ν] (B D n : ℕ) :
    ∫⁻ T, (cappedCount B D n T:ℝ≥0∞) ∂gw ν = cappedMean ν B ^ n * ν {D} := by
  induction n with
  | zero =>
    simp only [pow_zero,one_mul]
    have he (T : Tree) : (cappedCount B D 0 T : ℝ≥0∞) =
        ({D} : Set ℕ).indicator (fun _ : ℕ => (1:ℝ≥0∞)) (T []) := by
      by_cases h : T [] = D
      · rw [Set.indicator_of_mem (show T [] ∈ ({D}:Set ℕ) from h)]; simp [cappedCount,h]
      · rw [Set.indicator_of_notMem (show T [] ∉ ({D}:Set ℕ) from h)]; simp [cappedCount,h]
    simp_rw [he]
    rw [(root_preserving ν).lintegral_comp (measurable_const.indicator (measurableSet_singleton _)),
      lintegral_indicator (measurableSet_singleton _),lintegral_const, Measure.restrict_apply_univ,one_mul]
  | succ n ih =>
    let F (k : ℕ) (X : ℕ → Tree) : ℝ≥0∞ := (cappedAtRoot B (cappedCount B D n) k X : ℕ)
    have hF (k : ℕ) : Measurable (F k) := measurable_from_top.comp
      (measurable_cappedAtRoot B (measurable_cappedCount B D n) k)
    have hFi (k : ℕ) : ∫⁻ X, F k X ∂Measure.infinitePi (fun _ : ℕ => gw ν) =
        (if k ≤ B then (k:ℝ≥0∞) else 0) * (cappedMean ν B ^ n * ν {D}) := by
      by_cases hk : k ≤ B
      · simp only [F,cappedAtRoot,hk,ite_true,Nat.cast_sum]
        have hm : Measurable (fun T => (cappedCount B D n T:ℝ≥0∞)) :=
          (measurable_of_countable (fun k : ℕ => (k:ℝ≥0∞))).comp (measurable_cappedCount B D n)
        rw [lintegral_finsetSum (f:=fun i (X : ℕ→Tree) => (cappedCount B D n (X i):ℝ≥0∞)) _ (fun i _ => hm.comp (measurable_pi_apply i))]
        have he (i : ℕ) : ∫⁻ X : ℕ→Tree, (cappedCount B D n (X i):ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ=>gw ν) = cappedMean ν B^n*ν {D} :=
          ((measurePreserving_eval_infinitePi (fun _ : ℕ=>gw ν) i).lintegral_comp hm).trans ih
        simp only [he,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      · simp [F,cappedAtRoot,hk]
    change (∫⁻ T, F (T []) (forest [] T) ∂gw ν) = _
    rw [offspring_and_forest ν F hF]
    simp_rw [hFi, ← mul_assoc]
    rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_right]
    change cappedMean ν B * cappedMean ν B ^ n * ν {D} = _
    rw [pow_succ']

#print axioms KiwiLean.S0012.cappedCount_mean
end KiwiLean.S0012
