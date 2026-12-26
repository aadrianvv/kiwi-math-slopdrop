import KiwiLean.R033.ReverseHeightMoment

/-! Expose any one independent Brownian sample in the reversed finite
chain and integrate its height against the full-window restriction. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

def reverseSlabJoin (F : FBM (1/2)) {k : ℕ} (i : Fin (k+1)) :
    F.Ω × (Fin k → F.Ω) ≃ᵐ (Fin (k+1) → F.Ω) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => F.Ω) i).symm

theorem reverseSlabJoin_here (F : FBM (1/2)) {k : ℕ} (i : Fin (k+1))
    (z : F.Ω × (Fin k → F.Ω)) : reverseSlabJoin F i z i = z.1 :=
  congrArg Prod.fst ((reverseSlabJoin F i).symm_apply_apply z)

theorem reverseSlabJoin_other (F : FBM (1/2)) {k : ℕ} (i : Fin (k+1))
    (z : F.Ω × (Fin k → F.Ω)) (j : Fin k) : reverseSlabJoin F i z (i.succAbove j) = z.2 j :=
  congrArg (fun q => q.2 j) ((reverseSlabJoin F i).symm_apply_apply z)

theorem reverseSlabJoin_law (F : FBM (1/2)) {k : ℕ} (i : Fin (k+1)) :
    MeasurePreserving (reverseSlabJoin F i)
      (F.μ.prod (reverseWindowMeasure F k)) (reverseWindowMeasure F (k+1)) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => F.μ) i).symm

theorem reverseSlabJoin_control (F : FBM.{0} (1/2)) (l s : ℝ) {k : ℕ} (i : Fin (k+1)) :
    ReverseHeightControl F (reverseLevel l s (i.val+1))
      (fun z t => reverseWindowHistory F l s (k+1) (reverseSlabJoin F i z) 0 t) := by
  intro x v u t
  dsimp only
  rw [reverseWindowHistory_zero,reverseWindowHistory_zero,← Finset.sum_sub_distrib,
    Fin.sum_univ_succAbove _ i]
  simp only [reverseSlabJoin_here,reverseSlabJoin_other,sub_self,Finset.sum_const_zero,add_zero]
  let a := reverseLevel l s (i.val+1)
  have bd (w : F.Ω) : |(reverseSlab F l s i.val).X t w| ≤
      sqrt 2 * blockHeight F a w * exp (-(1/2:ℝ) * |t-log a|) :=
    (reverseSlab_profile F l s i.val t w).trans
      (mul_le_mul_of_nonneg_left (profile_half _ _)
        (mul_nonneg (sqrt_nonneg _) (blockHeight_nonneg ..)))
  rw [add_mul]
  linarith only [(le_abs_self _).trans (bd u),(neg_le_abs _).trans (bd v)]

theorem reverse_slab_posterior (F : FBM.{0} (1/2)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l s : ℝ} {K : ℕ}, l ≤ reverseClock s 1 → reverseClock s K ≤ l →
      ∀ {f : ℝ → ℝ}, Continuous f → (∀ t ∈ Icc l s, 0 ≤ f t) → ∀ i : Fin K,
      let W := reverseWindowMeasure F K
      let A := reverseWindowEvent F l s K f
      (∫ w in A, blockHeight F (reverseLevel l s (i.val+1)) (w i) ∂W)/W.real A ≤ C := by
  obtain ⟨C,cp,price⟩ := reverse_height_moment F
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
      (fun w => blockHeight F a (w i)) A
    simp only [reverseSlabJoin_here] at cost
    rw [mass,← cost,← pre]
    exact H

#print axioms reverse_slab_posterior
end KiwiLean.R033
