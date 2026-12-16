import KiwiLean.R398.WiredMarginals

/-!
# From a common-circuit coupling to both conditional comparisons (18)

On failure a boundary arm still needs the short arm in the fresh copy.
Only the existence and failure probability of the circuit coupling
enter; independence of the failure indicator is not an assumption.
-/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Set MeasureTheory
noncomputable section

structure CircuitPair (U V : Set Site) (ℓ : ℝ) where
  law : Measure (Config × Config)
  probability : IsProbabilityMeasure law
  left : MeasurePreserving Prod.fst law (reachLaw U (100*ℓ))
  right : MeasurePreserving Prod.snd law (reachLaw V (100*ℓ))
  failure : Set (Config × Config)
  measurable : MeasurableSet failure
  success : ∀ p ∉ failure, SharedCircuit (inner ℓ) U V p.1 p.2

attribute [instance] CircuitPair.probability

private theorem abs_measure_diff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A B E : Set Ω} (ok : ∀ x ∉ E, x ∈ A ↔ x ∈ B) :
    |μ.real A - μ.real B| ≤ μ.real E := by
  have ab : A ⊆ B ∪ E := fun x h => or_iff_not_imp_right.mpr (fun out => (ok x out).mp h)
  have ba : B ⊆ A ∪ E := fun x h => or_iff_not_imp_right.mpr (fun out => (ok x out).mpr h)
  have u := (measureReal_mono (μ := μ) ab).trans (measureReal_union_le _ _)
  have v := (measureReal_mono (μ := μ) ba).trans (measureReal_union_le _ _)
  exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩

private theorem abs_integral_diff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f g : Ω → ℝ} {E : Set Ω} (me : MeasurableSet E)
    (fi : Integrable f μ) (gi : Integrable g μ) (fb : ∀ x, f x ∈ Icc (0:ℝ) 1)
    (gb : ∀ x, g x ∈ Icc (0:ℝ) 1) (ok : ∀ x ∉ E, f x = g x) :
    |(∫ x, f x ∂μ) - (∫ x, g x ∂μ)| ≤ μ.real E := by
  rw [← integral_sub fi gi,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := (integrable_const (μ := μ) (1:ℝ)).indicator me
  have step : (fun x => ‖f x - g x‖) ≤ E.indicator (fun _ => (1:ℝ)) := by
    intro x
    change ‖f x - g x‖ ≤ _
    by_cases h : x ∈ E
    · rw [indicator_of_mem h,Real.norm_eq_abs]
      obtain ⟨fa,fb'⟩ := fb x
      obtain ⟨ga,gb'⟩ := gb x
      exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
    · rw [indicator_of_notMem h,ok x h,sub_self,norm_zero]
  have estimate := integral_mono (fi.sub gi).norm hi step
  rw [integral_indicator me,setIntegral_const,smul_eq_mul,mul_one] at estimate
  exact estimate

namespace CircuitPair

variable {U V : Set Site} {ℓ : ℝ} (pair : CircuitPair U V ℓ)

def error : ℝ := pair.law.real pair.failure

theorem error_nonneg : 0 ≤ pair.error := measureReal_nonneg

theorem compare_arm (u : Domain U) (v : Domain V) (lp : 1 ≤ ℓ)
    (subU : inner ℓ ⊆ U) (subV : inner ℓ ⊆ V) :
    |condArm U ℓ - condArm V ℓ| ≤ pair.error * diskProb (50*ℓ) := by
  rw [← refreshed_arm u lp pair.left,← refreshed_arm v lp pair.right]
  let E := pair.failure ×ˢ {ω | EuclideanArm (50*ℓ) ω}
  have eq : (pair.law.prod (siteLaw critical)).real E = pair.error * diskProb (50*ℓ) := by
    rw [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
    rfl
  rw [← eq]
  apply abs_measure_diff
  rintro ⟨p,ξ⟩ out
  by_cases fail : p ∈ pair.failure
  · have no : ¬ EuclideanArm (50*ℓ) ξ := fun h => out ⟨fail,h⟩
    have pos : 0 < 50*ℓ := by linarith
    exact iff_of_false (fun h => no (refreshed_short_arm pos subU h))
      (fun h => no (refreshed_short_arm pos subV h))
  · exact ((pair.success p fail).agree ξ).events.1

theorem compare_smooth {h : ℝ → ℝ} (win : Window h) (u : Domain U) (v : Domain V) (lp : 1 ≤ ℓ) :
    |condSmooth h U ℓ - condSmooth h V ℓ| ≤ pair.error := by
  rw [← win.refreshed_smooth u lp pair.left,← win.refreshed_smooth v lp pair.right]
  have mp : MeasurePreserving Prod.fst (pair.law.prod (siteLaw critical)) pair.law :=
    measurePreserving_fst
  rw [error,← mp.measureReal_preimage pair.measurable.nullMeasurableSet]
  apply abs_integral_diff (pair.measurable.preimage measurable_fst)
    (win.refreshed_integrable u lp pair.left) (win.refreshed_integrable v lp pair.right)
    (fun _ => win.sample_bounds _ _ _) (fun _ => win.sample_bounds _ _ _)
  exact fun p out => ((pair.success p.1 out).agree p.2).sample_eq h ℓ

end CircuitPair

end
end KiwiLean.R398.Arm
