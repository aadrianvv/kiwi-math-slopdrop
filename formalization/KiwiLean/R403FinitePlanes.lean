import KiwiLean.R403LiftedCuts

/-! # Removing the tilted walls from the central difference

Remove one supporting plane at a time. The part removed factors
through that plane, and the final difference vanishes fibrewise by
Fubini. No simultaneous choice of a null set for uncountably many
spectral projections is needed.
-/

set_option autoImplicit false

open Set Filter MeasureTheory TopologicalSpace
open scoped Classical
noncomputable section
namespace KiwiLean.R403.Trace

variable {E L H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : Set E → H →L[ℂ] H} {t : L →L[ℝ] E} {I : TracedIdeal (EndSec L H)}
    (Q : LiftedCuts P t I)

namespace LiftedCuts

theorem diff_eq (hP : Spectral P) {A B : Set E} (ha : MeasurableSet A)
    (hb : MeasurableSet B) :
    Q.cut (A \ B) = Q.cut A - Q.cut B * Q.cut A := by
  rw [Q.inter hP hb ha,inter_comm B A]
  ext1 f
  rw [sub_apply]
  apply Lp.ext
  filter_upwards [Q.acts _ (ha.diff hb) f,Q.acts _ ha f,Q.acts _ (ha.inter hb) f,
    Lp.coeFn_sub (Q.cut A f) (Q.cut (A ∩ B) f)] with s h₁ h₂ h₃ h₄
  rw [h₁,h₄,Pi.sub_apply,h₂,h₃,eq_sub_iff_add_eq]
  exact (hP.split (measurable_fibreCut ha (t s)) (measurable_fibreCut hb (t s)) (f s)).symm

theorem eq_off_null (hP : Spectral P) {A B N : Set E} (ha : MeasurableSet A)
    (hb : MeasurableSet B) (hn : ∀ s, MeasurableSet (fibreCut (t s) N))
    (hz : ∀ᵐ s, P (fibreCut (t s) N) = 0)
    (he : ∀ z ∉ N, z ∈ A ↔ z ∈ B) :
    Q.cut A = Q.cut B := by
  have hh : A \ N = B \ N := by
    ext z
    by_cases h : z ∈ N
    · simp [h]
    · simp [h,he z h]
  ext1 f
  apply Lp.ext
  filter_upwards [Q.acts _ ha f,Q.acts _ hb f,hz] with s h₁ h₂ hs
  rw [h₁,h₂,← hP.diff_null (measurable_fibreCut ha (t s)) (hn s) hs,
    ← hP.diff_null (measurable_fibreCut hb (t s)) (hn s) hs]
  change P (fibreCut (t s) (A \ N)) (f s) = P (fibreCut (t s) (B \ N)) (f s)
  rw [hh]

theorem compact_of_planes (hP : Spectral P) {κ : Type*} [Finite κ]
    (wall : κ → Set E) (hw : ∀ i, MeasurableSet (wall i)) {W : EndSec L H}
    (hc : ∀ i, W * Q.cut (wall i) ∈ I.comp)
    {A B N : Set E} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hn : ∀ s, MeasurableSet (fibreCut (t s) N))
    (hz : ∀ᵐ s, P (fibreCut (t s) N) = 0)
    (he : ∀ z ∉ N, (∀ i, z ∉ wall i) → (z ∈ A ↔ z ∈ B)) :
    W * (Q.cut A - Q.cut B) ∈ I.comp := by
  let _ := Fintype.ofFinite κ
  suffices ∀ (u : Finset κ) (C D : Set E), MeasurableSet C → MeasurableSet D →
      (∀ z ∉ N, (∀ i ∈ u, z ∉ wall i) → (z ∈ C ↔ z ∈ D)) →
      W * (Q.cut C - Q.cut D) ∈ I.comp by
    exact this Finset.univ A B ha hb fun z h h' => he z h fun i => h' i (Finset.mem_univ _)
  intro u
  induction u using Finset.induction_on with
  | empty =>
    intro C D hC hD h
    rw [Q.eq_off_null hP hC hD hn hz (fun z hz' => h z hz' (by simp)),sub_self,mul_zero]
    exact I.comp.zero_mem
  | @insert i u _ ih =>
    intro C D hC hD h
    have hr := ih (C \ wall i) (D \ wall i) (hC.diff (hw i)) (hD.diff (hw i)) (by
      intro z hz' ho
      by_cases hi : z ∈ wall i
      · simp [hi]
      have he' := h z hz' (by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact hi
        · exact ho j hj)
      simp [hi,he'])
    rw [Q.diff_eq hP hC (hw i), Q.diff_eq hP hD (hw i),sub_sub_sub_comm,
      ← mul_sub,mul_sub W,← mul_assoc W] at hr
    have hh := I.comp.add_mem hr (I.comp_right (hc i) (I.alg.sub_mem (Q.mem C hC) (Q.mem D hD)))
    rwa [sub_add_cancel] at hh

end LiftedCuts
end KiwiLean.R403.Trace
