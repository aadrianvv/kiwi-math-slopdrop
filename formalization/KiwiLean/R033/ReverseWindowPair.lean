import KiwiLean.R033.ReverseWindowSuffix
import KiwiLean.R033.WindowHistories
import KiwiLean.R033.PhysicalTerminalLaw

/-! The lower frequencies come first in the two-window representation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def windowPair (m : ℕ) (z : ReverseHistory) : C(ℝ,ℝ) × C(ℝ,ℝ) := (z m,z 0 - z m)

theorem reverseWindow_pair (F : FBM.{0} (1/2)) {l s : ℝ} {K m : ℕ}
    (wide : l ≤ reverseClock s 1) (cover : reverseClock s K ≤ l) (cut : l ≤ reverseClock s m)
    (hm : 0 < m)
    (L : PathLaw (windowKernel (exp l) (exp (reverseClock s m))))
    (R : PathLaw (windowKernel (exp (reverseClock s m)) (exp s))) :
    MeasurePreserving (windowPair m ∘ reverseWindowHistory F l s K)
      (reverseWindowMeasure F K) (L.rowMeasure.prod R.rowMeasure) := by
  obtain ⟨σ,_,prod⟩ := reverseWindow_product F cover cut
  let Q := (reverseProposals_standard F s).law hm
  let H : ReverseHead m → C(ℝ,ℝ) := fun w => ∑ i, w i
  have high : MeasurePreserving H (reverseProposals F s m) R.rowMeasure := by
    have eq : H = Q.path := by
      funext w
      ext t
      exact ContinuousMap.sum_apply _ _ _
    rw [eq]
    exact ⟨Q.path_meas,Q.path_law_unique R⟩
  have low : MeasurePreserving (reverseAt 0) σ L.rowMeasure := by
    have ms := (reverseAt_continuous 0).measurable
    have push : MeasurePreserving Prod.snd ((reverseProposals F s m).prod σ) σ := measurePreserving_snd
    refine ⟨ms,?_⟩
    rw [← (push.comp prod).map_eq,Measure.map_map ms (push.comp prod).measurable]
    exact (reverseWindow_suffix F wide cover cut L).map_eq
  have eq : windowPair m = Prod.map (reverseAt 0) H ∘ Prod.swap ∘ reverseSplit m := by
    funext z
    apply Prod.ext
    · rfl
    · ext t
      have e := congrArg (fun u : C(ℝ,ℝ) => u t) (reverse_rows_telescope 0 m z)
      simp only [suffixAt,Nat.zero_add,ContinuousMap.sum_apply,ContinuousMap.sub_apply] at e
      rw [← Fin.sum_univ_eq_sum_range] at e
      change (z 0 - z m) t = (∑ i : Fin m, reverseRows z i.val) t
      rw [ContinuousMap.sum_apply]
      exact e.symm
  rw [eq]
  exact (low.prod high).comp (Measure.measurePreserving_swap.comp prod)

#print axioms reverseWindow_pair
end KiwiLean.R033
