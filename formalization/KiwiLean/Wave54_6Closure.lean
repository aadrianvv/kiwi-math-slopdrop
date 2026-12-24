module

public import KiwiLean.Wave54_6

@[expose] public section

namespace KiwiLean.Wave54_6

variable {α : Type*} [DecidableEq α]

theorem legal_move_loss_bounds {legal : Finset α → α → Prop} {w : α → ℝ} {M : ℝ}
    {F : Finset α → ℝ} (hp : Persistent legal) (hv : IsValue legal w F)
    (hw : ∀ u, w u ≤ M) {s u} (hu : legal s u) :
    0 ≤ F s - (w u - F (s.erase u)) ∧
      F s - (w u - F (s.erase u)) ≤ 2 * (M - w u) := by
  obtain ⟨hl, hh⟩ := value_bounds hp hv hw s u hu
  constructor <;> linarith

theorem wave54_6_general_ranked_closure {legal : Finset α → α → Prop} {w : α → ℝ} {M : ℝ}
    {F : Finset α → ℝ} (hp : Persistent legal) (hv : IsValue legal w F)
    (hw : ∀ u, w u ≤ M) :
    (∀ s u, legal s u → w u ≤ F s + F (s.erase u) ∧
      F s + F (s.erase u) ≤ 2 * M - w u) ∧
    (∀ s u, legal s u → 0 ≤ F s - (w u - F (s.erase u)) ∧
      F s - (w u - F (s.erase u)) ≤ 2 * (M - w u)) ∧
    (∀ s u, legal s u → w u = M → F s = w u - F (s.erase u)) := by
  refine ⟨value_bounds hp hv hw, ?_, ?_⟩
  · intro s u hu
    exact legal_move_loss_bounds hp hv hw hu
  · intro s u hu hmax
    exact greedy hp hv hw hu hmax

section ConvexGame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

noncomputable def binaryWeight (red : E → Bool) (v : E) : ℝ :=
  if red v then 1 else 0

theorem exists_exposed_red_optimal (red : E → Bool) {s : Finset E}
    (h : ∃ u, exposed s u ∧ red u = true) :
    ∃ u, exposed s u ∧ red u = true ∧
      convexValue (binaryWeight red) s =
        1 - convexValue (binaryWeight red) (s.erase u) := by
  obtain ⟨u, hu, hr⟩ := h
  refine ⟨u, hu, hr, ?_⟩
  change convexValue (fun v => if red v then 1 else 0) s =
    1 - convexValue (fun v => if red v then 1 else 0) (s.erase u)
  exact every_exposed_red_is_optimal red hu hr

theorem every_exposed_red_own_reward_optimal (red : E → Bool) {s : Finset E} {u : E}
    (hu : exposed s u) (hr : red u = true) :
    ownRewardValue (binaryWeight red) s =
      1 + (∑ v ∈ s.erase u, binaryWeight red v) -
        ownRewardValue (binaryWeight red) (s.erase u) := by
  have hw : ∀ v, binaryWeight red v ≤ 1 := by
    intro v
    cases h : red v <;> simp [binaryWeight, h]
  have hmax : binaryWeight red u = 1 := by simp [binaryWeight, hr]
  simpa only [binaryWeight, hr, ite_true] using
    exposed_maximum_own_reward_optimal (binaryWeight red) hw hu hmax

theorem wave54_6_ranked_closure (red : E → Bool) :
    (∀ {s : Finset E}, (∃ u, exposed s u ∧ red u = true) →
      ∃ u, exposed s u ∧ red u = true ∧
        convexValue (binaryWeight red) s =
          1 - convexValue (binaryWeight red) (s.erase u)) ∧
    (∀ {s : Finset E} {u : E}, exposed s u → red u = true →
      convexValue (binaryWeight red) s =
        1 - convexValue (binaryWeight red) (s.erase u)) ∧
    (∀ {s : Finset E}, (∃ u, exposed s u ∧ red u = true) →
      ∃ u, exposed s u ∧ red u = true ∧
        ownRewardValue (binaryWeight red) s =
          1 + (∑ v ∈ s.erase u, binaryWeight red v) -
            ownRewardValue (binaryWeight red) (s.erase u)) ∧
    (∀ {s : Finset E} {u : E}, exposed s u → red u = true →
      ownRewardValue (binaryWeight red) s =
        1 + (∑ v ∈ s.erase u, binaryWeight red v) -
          ownRewardValue (binaryWeight red) (s.erase u)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s h
    exact exists_exposed_red_optimal red h
  · intro s u hu hr
    change convexValue (fun v => if red v then 1 else 0) s =
      1 - convexValue (fun v => if red v then 1 else 0) (s.erase u)
    exact every_exposed_red_is_optimal red hu hr
  · intro s h
    obtain ⟨u, hu, hr⟩ := h
    exact ⟨u, hu, hr, every_exposed_red_own_reward_optimal red hu hr⟩
  · intro s u hu hr
    exact every_exposed_red_own_reward_optimal red hu hr

#print axioms KiwiLean.Wave54_6.legal_move_loss_bounds
#print axioms KiwiLean.Wave54_6.wave54_6_general_ranked_closure
#print axioms KiwiLean.Wave54_6.every_exposed_red_own_reward_optimal
#print axioms KiwiLean.Wave54_6.wave54_6_ranked_closure

end ConvexGame

end KiwiLean.Wave54_6
