import KiwiLean.R033.ReverseWindowPair
import KiwiLean.R033.SectionSelector
import KiwiLean.R033.WindowHistoryStationary

/-! Exact two-path formula for the conditioned law, including a
selection on the low frequencies. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal MeasureTheory Topology

variable {F : FBM.{0} (1/2)} {P : ℕ → ProbabilityMeasure ReverseHistory}
    {s C : ℝ} {l : ℕ → ℝ} {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ}

def addPaths (z : C(ℝ,ℝ) × C(ℝ,ℝ)) := z.1 + z.2

theorem addPaths_meas : Measurable addPaths :=
  (show Continuous addPaths by unfold addPaths; fun_prop).measurable

theorem addPaths_pair (m : ℕ) (z : ReverseHistory) : addPaths (windowPair m z) = z 0 := by
  change z m + (z 0 - z m) = z 0
  abel

theorem WindowHistories.pair (p : WindowHistories F P s l K g)
    (n : ℕ) {m : ℕ} (hm : 0 < m) (cut : l n ≤ reverseClock s m)
    (L : PathLaw (windowKernel (exp (l n)) (exp (reverseClock s m))))
    (R : PathLaw (windowKernel (exp (reverseClock s m)) (exp s))) :
    MeasurePreserving (windowPair m) (P n : Measure ReverseHistory)
      (ProbabilityTheory.cond (L.rowMeasure.prod R.rowMeasure)
        (addPaths ⁻¹' terminalTest (l n) s (g n))) := by
  have pair := reverseWindow_pair F (p.wide n) (p.cover n) cut hm L R
  have push := conditioned_preserving pair (addPaths_meas (terminalTest_meas (l n) s (g n)))
  have eq : (windowPair m ∘ reverseWindowHistory F (l n) s (K n)) ⁻¹'
      (addPaths ⁻¹' terminalTest (l n) s (g n)) =
      reverseWindowEvent F (l n) s (K n) (g n) := by
    ext w
    simp only [mem_preimage,Function.comp_apply,addPaths_pair]
    rfl
  rw [eq] at push
  have ms : Measurable (windowPair m) := (show Continuous (windowPair m) by
    unfold windowPair; fun_prop).measurable
  refine ⟨ms,?_⟩
  rw [← (p.law n).map_eq,Measure.map_map ms (p.law n).measurable]
  exact push.map_eq

theorem WindowHistories.pair_price (p : WindowHistories F P s l K g)
    (n : ℕ) {m : ℕ} (hm : 0 < m) (cut : l n ≤ reverseClock s m)
    (L : PathLaw (windowKernel (exp (l n)) (exp (reverseClock s m))))
    (R : PathLaw (windowKernel (exp (reverseClock s m)) (exp s)))
    {U E : Set C(ℝ,ℝ)} (mu : MeasurableSet U) (me : MeasurableSet E) :
    let A := addPaths ⁻¹' terminalTest (l n) s (g n)
    let W := L.rowMeasure.prod R.rowMeasure
    (P n : Measure ReverseHistory).real (reverseAt 0 ⁻¹' U ∩ reverseAt m ⁻¹' E) =
      W.real ((A ∩ addPaths ⁻¹' U) ∩ Prod.fst ⁻¹' E) / W.real A := by
  intro A W
  let D := addPaths ⁻¹' U ∩ Prod.fst ⁻¹' E
  have md : MeasurableSet D := (addPaths_meas mu).inter (measurable_fst me)
  have eq : reverseAt 0 ⁻¹' U ∩ reverseAt m ⁻¹' E = windowPair m ⁻¹' D := by
    ext z
    simp only [D,mem_inter_iff,mem_preimage,addPaths_pair]
    rfl
  rw [eq,measureReal_def,(p.pair n hm cut L R).measure_preimage md.nullMeasurableSet,
    cond_apply' md,show A ∩ D = _ from (inter_assoc A (addPaths ⁻¹' U) (Prod.fst ⁻¹' E)).symm]
  simp only [Measure.real,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv]
  exact mul_comm ..

theorem WindowHistories.pair_select (p : WindowHistories F P s l K g)
    (n : ℕ) {m : ℕ} (hm : 0 < m) (cut : l n ≤ reverseClock s m)
    (L : PathLaw (windowKernel (exp (l n)) (exp (reverseClock s m))))
    (R : PathLaw (windowKernel (exp (reverseClock s m)) (exp s)))
    {U : Set C(ℝ,ℝ)} (mu : MeasurableSet U)
    (γ : Measure C(ℝ,ℝ)) [IsFiniteMeasure γ] (dom : γ ≤ L.rowMeasure) (r d : ℝ) :
    let A := addPaths ⁻¹' terminalTest (l n) s (g n)
    let W := L.rowMeasure.prod R.rowMeasure
    let V := γ.prod R.rowMeasure
    ∃ E : Set C(ℝ,ℝ), MeasurableSet E ∧
      r * (V.real (A ∩ addPaths ⁻¹' U) / W.real A) - d * (V.real A / W.real A) ≤
      r * (P n : Measure ReverseHistory).real (reverseAt 0 ⁻¹' U ∩ reverseAt m ⁻¹' E)
        - d * (P n : Measure ReverseHistory).real (reverseAt m ⁻¹' E) := by
  intro A W V
  have ma : MeasurableSet A := addPaths_meas (terminalTest_meas ..)
  obtain ⟨E,me,h⟩ := section_selector _ _ R.rowMeasure dom (ma.inter (addPaths_meas mu)) ma r d
  refine ⟨E,me,?_⟩
  have eq := p.pair_price n hm cut L R MeasurableSet.univ me
  simp only [preimage_univ,univ_inter,inter_univ] at eq
  rw [p.pair_price n hm cut L R mu me,eq]
  simp only [← mul_div_assoc,← sub_div]
  exact div_le_div_of_nonneg_right h measureReal_nonneg

#print axioms WindowHistories.pair_select
end KiwiLean.R033
