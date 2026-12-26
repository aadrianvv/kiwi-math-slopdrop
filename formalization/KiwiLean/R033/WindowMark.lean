import KiwiLean.R033.WindowRegroup
import KiwiLean.R033.SignedLaplaceMixing

/-! A selected initial path with arbitrary auxiliary randomness has the
same asymptotic terminal test probabilities as the unmarked process. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

variable {F : FBM.{0} (1/2)} {P : ℕ → ProbabilityMeasure ReverseHistory}
    {s : ℝ} {l : ℕ → ℝ} {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ}

theorem WindowHistories.mark_select (p : WindowHistories F P s l K g)
    (n : ℕ) {m : ℕ} (hm : 0 < m) {b : ℝ} (low : exp (l n) ≤ b)
    (cut : b ≤ exp (reverseClock s m))
    (L : PathLaw (windowKernel (exp (l n)) b)) (R : PathLaw (windowKernel b (exp s)))
    {τ : Measure C(ℝ,ℝ)} [IsFiniteMeasure τ] (dom : τ ≤ L.rowMeasure)
    {U : Set C(ℝ,ℝ)} (mu : MeasurableSet U) (r d : ℝ) :
    let A := terminalTest (l n) s (g n)
    let W := pathSumLaw L.rowMeasure R.rowMeasure
    let V := pathSumLaw τ R.rowMeasure
    ∃ E : Set C(ℝ,ℝ), MeasurableSet E ∧
      r * (V.real (A ∩ U) / W.real A) - d * (V.real A / W.real A) ≤
      r * (P n : Measure ReverseHistory).real (reverseAt 0 ⁻¹' U ∩ reverseAt m ⁻¹' E)
        - d * (P n : Measure ReverseHistory).real (reverseAt m ⁻¹' E) := by
  intro A W V
  have high := exp_le_exp.mpr (show reverseClock s m ≤ s by
    unfold reverseClock
    exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))))
  let B := clipBrownWindow F (exp_pos _) (low.trans cut)
  let D := clipBrownWindow F (exp_pos _) high
  let M := clipBrownWindow F ((exp_pos _).trans_le low) cut
  obtain ⟨γ,_,le,eq⟩ := pathSumLaw_slide L R B D M dom
  have ww : W = pathSumLaw B.rowMeasure D.rowMeasure :=
    (pathSumLaw_window L R (independentWindow B D)).trans
      (pathSumLaw_window B D (independentWindow B D)).symm
  have ma : MeasurableSet A := terminalTest_meas ..
  change V = _ at eq
  have h := p.pair_select n hm (exp_le_exp.mp (low.trans cut)) B D mu γ le r d
  rw [ww,eq]
  simp only [pathSumLaw,measureReal_def,Measure.map_apply addPaths_meas (ma.inter mu),
    Measure.map_apply addPaths_meas ma,preimage_inter]
  exact h

#print axioms WindowHistories.mark_select
end KiwiLean.R033
