import KiwiLean.R033.SignedReverseTests

/-! Translate the frequency cut to any fixed log clock. A larger wall
in the limit preserves each finite test. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM

theorem reverseTests_translate {Y Z : Type} (y : Y → ℝ → ℝ) (x : Z → ℝ → ℝ)
    (u : Y) (v : Z) (s hi J D b : ℝ) (n : ℕ) (f g : ℝ → ℝ)
    (read : ∀ t, y u t = x v (t + b))
    (wall : ∀ t, g (t + b) ≤ f t)
    (h : v ∈ reverseTests (s+b) (hi+b) J D g x n) :
    u ∈ reverseTests s hi J D f y n := by
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rw [read]
    have e := h.1 (t+b) ⟨add_le_add_left ht.1 _,add_le_add_left ht.2 _⟩
    simpa only [reverseEnvelope,add_sub_add_right_eq_sub] using e
  · intro t ht
    rw [read]
    have e := h.2.1 (t+b) ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    exact e.trans (add_le_add_left (wall t) _)
  · intro t ht
    rw [read]
    have e := h.2.2 (t+b) ⟨by linarith only [ht.1],by linarith only [ht.2]⟩
    rw [add_sub_add_right_eq_sub] at e
    exact e.trans (sub_le_sub (wall t) le_rfl)

variable {Y : Type} [MeasurableSpace Y]
structure ReverseObservation (F : FBM.{0} (1/2)) (P : ProbabilityMeasure Y)
    (s : ℝ) (f : ℝ → ℝ) (y : Y → ℝ → ℝ) (width : ℝ) where
  W : Measure (DyadicWorld F)
  [prob : IsProbabilityMeasure W]
  ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W
  noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ)
  h : ℕ
  h2 : 2 ≤ h
  S : Set ℝ
  ne : S.Nonempty
  band : ∀ t ∈ S, 2 ≤ exp t ∧ exp t ≤ (h:ℝ)+2
  g : ℝ → ℝ
  cg : Continuous g
  gp : ∀ t ∈ S, 0 ≤ g t
  K : ℕ
  sg : Bool
  inside : Icc (cutClock K-width) (cutClock K) ⊆ S
  wall : ∀ t, g (t + (cutClock K-s)) ≤ f t
  project : DyadicWorld F → Y
  read : ∀ z t, y (project z) t =
    physicalHalfRead F h (fun i => cutSign sg (z i).1) (cutClock K) false (t+(cutClock K-s))
  law : ∀ B : Set Y, MeasurableSet B →
    let A := physicalSignedEvent F h S g g
    (P : Measure Y).real B = W.real (A ∩ project ⁻¹' B) / W.real A
attribute [instance] ReverseObservation.prob

#print axioms reverseTests_translate
end KiwiLean.R033
