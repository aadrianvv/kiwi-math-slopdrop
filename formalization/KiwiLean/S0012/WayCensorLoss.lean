import KiwiLean.S0012.StemSideFresh
import KiwiLean.S0012.GenerationTests
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! Actual uncensored waypoint probabilities bound the censorship loss,
uniformly conditionally on a prescribed marked stem. These estimates do
not impose independence between different side branches or higher ranks. -/
namespace KiwiLean.S0012
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical BigOperators
noncomputable section

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

theorem nearMarker_upper (D L : ℕ) : gw ν {T | nearMarker D L T} ≤ ∑ j∈Finset.range (L+1), (offspringMean ν)^j * ν {D} := by
  let f := fun T : Tree => ({D}:Set ℕ).indicator (fun _ => (1:ℝ≥0∞)) (T [])
  have hD : Measurable f := (measurable_const.indicator (measurableSet_singleton D)).comp (measurable_pi_apply [])
  have hI : ∫⁻ T, f T ∂gw ν = ν {D} := by
    unfold f
    rw [(root_preserving ν).lintegral_comp (measurable_const.indicator (measurableSet_singleton D)),lintegral_indicator (measurableSet_singleton _),lintegral_const,Measure.restrict_apply_univ,one_mul]
  let E := fun j : ℕ => {T : Tree | 1 ≤ generationTest T j f}
  have hsub : {T : Tree | nearMarker D L T} ⊆ ⋃ j∈Finset.range (L+1),E j := by
    rintro T ⟨v,hv,hl,hdeg⟩
    refine Set.mem_iUnion₂.mpr ⟨v.length,Finset.mem_range.mpr (by omega),?_⟩
    have hmem : v∈level T v.length := (mem_level T _ v).mpr ⟨rfl,hl⟩
    have hle := Finset.single_le_sum (f:=fun a => f (below T a)) (fun _ _=>bot_le) hmem
    have he : f (below T v)=1 := by simp [f,below,hdeg]
    change 1≤generationTest T v.length f
    rw [←he];exact hle
  apply (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  apply Finset.sum_le_sum; intro j _
  have hx := meas_ge_le_lintegral_div (μ:=gw ν) (f:=fun T => generationTest T j f) (measurable_generationTest j hD).aemeasurable
    (by norm_num : (1:ℝ≥0∞)≠0) (by norm_num : (1:ℝ≥0∞)≠∞)
  simpa only [div_one,generationTest_expected ν j hD,hI,E] using hx

theorem Schedule.fixed_stem_censor_loss (s : Schedule) (n : ℕ) (w : Address)
    (hc : ∀ j, n<j → j<s.far n → s.cap n < s.marker j ∧ s.cap j < s.marker n ∧ s.marker n ≠ s.marker j) :
    gw ν {T | way (s.cap n) (s.marker n) T w ∧ ¬ s.route (fun Y => s.CensoredOK Y n) n T w} ≤
      ((sideRoots (s.cap n) w).card:ℝ≥0∞) * gw ν {T | way (s.cap n) (s.marker n) T w} *
        (∑ j∈Finset.Ioo n (s.far n), gw ν {U | nearMarker (s.marker j) (s.depth j) U}) := by
  let A := {T : Tree | way (s.cap n) (s.marker n) T w}
  let H := sideRoots (s.cap n) w
  let J := Finset.Ioo n (s.far n)
  let E (a : Address) (j : ℕ) := A ∩ (fun T => below T a) ⁻¹' {U | nearMarker (s.marker j) (s.depth j) U}
  have hs : {T | way (s.cap n) (s.marker n) T w ∧ ¬ s.route (fun Y => s.CensoredOK Y n) n T w} ⊆
      ⋃ a∈H,⋃ j∈J,E a j := by
    rintro T ⟨hw,hn⟩
    by_contra hnot
    apply hn (s.censored_route_of_sides_clean n hc hw ?_)
    intro a ha j hj hfar he
    exact hnot (Set.mem_iUnion₂.mpr ⟨a,ha,Set.mem_iUnion₂.mpr ⟨j,Finset.mem_Ioo.mpr ⟨hj,hfar⟩,hw,he⟩⟩)
  apply (measure_mono hs).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ a∈H,∑ j∈J,gw ν (E a j) := Finset.sum_le_sum fun a _=> measure_biUnion_finset_le _ _
    _ = ∑ _a∈H,gw ν A*(∑ j∈J,gw ν {U | nearMarker (s.marker j) (s.depth j) U}) := by
      apply Finset.sum_congr rfl; intro a ha
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
      exact side_way_independent ν _ _ ha (measurableSet_nearMarker _ _)
    _ = _ := by simp [A,H,J,nsmul_eq_mul,mul_assoc]

#print axioms nearMarker_upper
#print axioms Schedule.fixed_stem_censor_loss
end
end KiwiLean.S0012
