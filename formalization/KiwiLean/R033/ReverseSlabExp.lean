import KiwiLean.R033.ReverseHeightExp
import KiwiLean.R033.ReverseSlabPosterior

/-! Uniform posterior exponential moments at any slab index. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem reverse_slab_exp (F : FBM.{0} (1/2)) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l s : ℝ} {K : ℕ}, l ≤ reverseClock s 1 → reverseClock s K ≤ l →
      ∀ {f : ℝ → ℝ}, Continuous f → (∀ t ∈ Icc l s, 0 ≤ f t) → ∀ i : Fin K,
      let W := reverseWindowMeasure F K
      let A := reverseWindowEvent F l s K f
      (∫ w in A, exp (r * blockHeight F (reverseLevel l s (i.val+1)) (w i)) ∂W)/W.real A ≤ C := by
  obtain ⟨C,cp,price⟩ := reverse_height_exp F r
  refine ⟨C,cp,?_⟩
  intro l s K wide cover f cf fp i W A
  cases K with
  | zero => exact Fin.elim0 i
  | succ k =>
    obtain ⟨Q,T,p,read⟩ := reverseWindow_law F wide cover
    let e := reverseSlabJoin F i
    let a := reverseLevel l s (i.val+1)
    have ctrl : ReverseHeightControl F a (fun z t => Q.X t ((T ∘ e) z)) := by
      simp only [Function.comp_apply,read]
      exact reverseSlabJoin_control F l s i
    have pe := reverseSlabJoin_law F i
    have H := price _ wide cf fp Q (T ∘ e) (p.comp pe) (reverseLevel_pos ..) ctrl
    let S := below Q.X (Icc l s) f
    have ms : MeasurableSet S := light_window_below_meas Q _
      (nonempty_Icc.mpr (reverseWindow_lt wide).le) cf
    have pre : T ⁻¹' S = A := by
      ext w
      simp only [S,Set.mem_preimage,below,Set.mem_ofPred_eq,read,A,reverseWindowEvent,historyTest]
    have mass : W.real A = Q.μ.real S := by
      rw [← pre]
      exact congrArg ENNReal.toReal (p.measure_preimage ms.nullMeasurableSet)
    have cost := pe.setIntegral_preimage_emb e.measurableEmbedding
      (fun w => exp (r * blockHeight F a (w i))) A
    simp only [reverseSlabJoin_here] at cost
    rw [mass,← cost,← pre]
    exact H

#print axioms reverse_slab_exp
end KiwiLean.R033
