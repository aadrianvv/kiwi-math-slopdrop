import KiwiLean.R007.UnitPinnedBox
import KiwiLean.R007.UnitPatchDominance
import KiwiLean.R007.JointGramLaw
/-! Every moving unit block in every interval admits a uniform strictly positive negative-level mass. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal RealInnerProductSpace
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
include law in
theorem uniform_unit_support : ∃ p : ℝ, 0<p ∧ p≤1 ∧ ∀ {s T : ℝ}, 0≤s → s+1≤T →
    ∀ {ι : Type} [Countable ι] (x : ι → ℝ), (∀ i, x i∈Icc 0 1) →
    p ≤ P.real {w | ∀ i, J (interior T (s+x i)) w ≤ -1} := by
  refine ⟨P.real (pinnedNegative J),pinnedNegative_pos law,?_,?_⟩
  · simpa only [probReal_univ] using (measureReal_mono (subset_univ (pinnedNegative J)) (measure_ne_top P _))
  intro s T hs hT ι _ x hx
  let u := fun i => interior T (s+x i)
  let v := fun i => patchLoad s (T-s-1) (x i)
  let event := {f : ι → ℝ | ∀ i, f i ≤ -1}
  have me : MeasurableSet event := by
    simp only [event,ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i) measurable_const
  have eq := (joint_gram_law law law u v (fun i j => window_patch_gram hs hT (hx i) (hx j))).measure_mem_eq (s:=event) me
  change P.real (pinnedNegative J) ≤ (P ((fun w i => J (u i) w) ⁻¹' event)).toReal
  rw [eq]
  exact pinned_patch_minimum law s (T-s-1) x hx

#print axioms uniform_unit_support
end KiwiLean.R007.Gaussian
