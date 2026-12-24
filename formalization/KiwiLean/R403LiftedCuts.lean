import KiwiLean.R403RidgeSigned
import KiwiLean.R403SpectralBands

/-! # Lifting all joint cuts inside the packet trace algebra

The same choice of lifted projection is used for every occurrence of a
Borel set. The algebra, trace and compact ideal all come from the same
packet frame. The subsequent calculations require only the fibre law
and the spectral properties of the original projection-valued measure.
-/

set_option autoImplicit false

open Set Filter MeasureTheory TopologicalSpace
open scoped Classical
noncomputable section
namespace KiwiLean.R403.Trace

variable {E L H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [MeasurableSpace L] [BorelSpace L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure LiftedCuts (P : Set E → H →L[ℂ] H) (t : L →L[ℝ] E)
    (I : TracedIdeal (EndSec L H)) where
  cut : Set E → EndSec L H
  acts : ∀ B, MeasurableSet B → Acts (cut B) (fun s => P (fibreCut (t s) B))
  proj : ∀ B, MeasurableSet B → IsStarProjection (cut B)
  mem : ∀ B, MeasurableSet B → cut B ∈ I.alg

variable {P : Set E → H →L[ℂ] H} {t : L →L[ℝ] E} {I : TracedIdeal (EndSec L H)}
    {A B C D : Set E}

theorem PacketSystem.lifted_cuts {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] [SeparableSpace H] {W : PacketSystem L F H} (s : W.system.Seeds)
    {T : E → H →L[ℂ] H} {Y : E → EndSec L H}
    (hp : ∀ B, MeasurableSet B → IsStarProjection (P B)) (ht : HasMoments P T)
    (hy : ∀ y, Acts (Y y) (twistedTranslation t T y))
    (hc : ∀ i y, Commute (W.X i) (Y y) ∧ Commute (star (W.X i)) (Y y)) :
    Nonempty (LiftedCuts P t s.frame.ideal) := by
  have hex (B : Set E) : ∃ Q : EndSec L H, MeasurableSet B →
      Acts Q (fun x => P (fibreCut (t x) B)) ∧ IsStarProjection Q ∧ Q ∈ W.alg := by
    by_cases h : MeasurableSet B
    · obtain ⟨Q,hQ,hQ'⟩ := shifted_exists hp ht hy hc h
      exact ⟨Q,fun _ => ⟨hQ,hQ'⟩⟩
    exact ⟨0,fun h' => (h h').elim⟩
  choose Q hQ using hex
  exact ⟨⟨Q,fun B h => (hQ B h).1,fun B h => (hQ B h).2.1,fun B h => (hQ B h).2.2⟩⟩

namespace LiftedCuts

variable (Q : LiftedCuts P t I)

omit [FiniteDimensional ℝ E] in
theorem orthogonal (hP : Spectral P) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hd : Disjoint A B) : Q.cut A * Q.cut B = 0 :=
  (Q.acts _ ha).orthogonal (Q.acts _ hb) (fun s =>
    hP.orthogonal (measurable_fibreCut ha (t s)) (measurable_fibreCut hb (t s))
      (hd.preimage (fun x => t s+x)))

omit [FiniteDimensional ℝ E] in
theorem inter (hP : Spectral P) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Q.cut A * Q.cut B = Q.cut (A ∩ B) := by
  ext1 f
  rw [mul_apply_eq_comp]
  apply Lp.ext
  filter_upwards [Q.acts _ ha (Q.cut B f),Q.acts _ hb f,Q.acts _ (ha.inter hb) f]
    with s h₁ h₂ h₃
  rw [h₁,h₂,h₃,hP.inter (measurable_fibreCut ha (t s)) (measurable_fibreCut hb (t s))]
  rfl

omit [FiniteDimensional ℝ E] in
theorem commute (hP : Spectral P) (ha : MeasurableSet A) (hb : MeasurableSet B) :
    Commute (Q.cut A) (Q.cut B) := by
  rw [Commute,SemiconjBy,Q.inter hP ha hb,Q.inter hP hb ha,inter_comm]

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem signed (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hc : MeasurableSet C) (hd : MeasurableSet D)
    (h : ∀ᵐ s : L, P (fibreCut (t s) A) - P (fibreCut (t s) B) =
      P (fibreCut (t s) C) - P (fibreCut (t s) D)) :
    Q.cut A - Q.cut B = Q.cut C - Q.cut D := by
  ext1 f
  rw [sub_apply,sub_apply]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (Q.cut A f) (Q.cut B f),Lp.coeFn_sub (Q.cut C f) (Q.cut D f),
    Q.acts _ ha f,Q.acts _ hb f,Q.acts _ hc f,Q.acts _ hd f,h]
    with s h₁ h₂ h₃ h₄ h₅ h₆ h₇
  rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,h₃,h₄,h₅,h₆]
  exact congrArg (fun U : H →L[ℂ] H => U (f s)) h₇

end LiftedCuts
end KiwiLean.R403.Trace
