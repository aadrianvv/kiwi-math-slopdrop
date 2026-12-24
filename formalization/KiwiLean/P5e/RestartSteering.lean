import KiwiLean.P5e.RestartDelay
import KiwiLean.P5e.RestartConditional

namespace KiwiLean.P5e.Restart
open MeasureTheory ProbabilityTheory Filter Set KiwiLean.P5d
open scoped NNReal ENNReal Topology
noncomputable section

variable {τ : Path → ℝ≥0∞} {A : Set Path} {R : ℝ≥0}
  {E : Type*} [MeasurableSpace E] {g : Path → E}

/-- The steering target may be selected using the position at the start
of the steering window, before the window has been observed. -/
theorem Decided.steer_window (ha : Decided τ A) (ht : Stop τ)
    (hg : Legal τ g) {S : Set (E × Piece)} (hS : MeasurableSet S) :
    Decided (delay τ R) (A ∩ (fun x => (g x,normWindow R (fresh τ x))) ⁻¹' S) := by
  let f (x : Path) := (g x,normWindow R (fresh τ x))
  have hm : Measurable f := hg.1.prodMk ((normWindow_meas _).comp (fresh_meas ht))
  refine ⟨ha.1.inter (hS.preimage hm),?_⟩
  intro x hx
  obtain ⟨hf,hA⟩ := ha.2 x hx.1
  have hd : delay τ R x ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hf,ENNReal.coe_ne_top⟩
  refine ⟨hd,fun y he => ?_⟩
  have hrep : delay τ R = Restart.after τ (fun _ => (R:ℝ≥0∞)) := rfl
  rw [hrep] at hd he
  obtain ⟨hp,hq⟩ := agree_after ht hd he
  have hn : normWindow R (fresh τ y) = normWindow R (fresh τ x) := by
    apply ContinuousMap.ext
    intro u
    rw [normWindow_apply,normWindow_apply]
    have hu : time u ≤ 1 := u.property.2
    have hl : R * time u ≤ R := mul_le_of_le_one_right bot_le hu
    rw [hq _ (by simpa only [ENNReal.toNNReal_coe] using hl)]
  refine ⟨hA y hp, ?_⟩
  change (g y,normWindow R (fresh τ y)) ∈ S
  rw [← hg.2 x y hf hp, hn]
  exact hx.2

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {X : Ω → ℕ → VectorD 2} {B : ProbabilityMeasure Piece}

theorem steer_probability (hB : BrownianMesh X μ B) (ht : Stop τ)
    (ha : Decided τ A) (hR : 0 < R) (hg : Legal τ g)
    {S : Set (E × Piece)} (hS : MeasurableSet S) {c : ℝ} (hc : 0 ≤ c)
    (hsec : ∀ x ∈ A, c ≤ (B : Measure Piece).real (Prod.mk (g x) ⁻¹' S)) :
    c * (Law B).real A ≤ (Law B).real
      (A ∩ (fun x => (g x,normWindow R (fresh τ x))) ⁻¹' S) := by
  let f (x : Path) := (g x,normWindow R (fresh τ x))
  change c * (Law B A).toReal ≤ (Law B (A ∩ f ⁻¹' S)).toReal
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
  rw [ENNReal.ofReal_mul hc,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact continuation_bound ha.1 hg.1 ((normWindow_meas R).comp (fresh_meas ht))
    hS (restart_joint hB ht ha hR hg)
    (fun x hx => ENNReal.ofReal_le_of_le_toReal (hsec x hx))

#print axioms Decided.steer_window
#print axioms steer_probability
end
end KiwiLean.P5e.Restart
