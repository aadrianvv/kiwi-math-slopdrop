module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Data.Finset.Max
/-! Wave 54.6: the weighted minimax inequality for persistent removals. -/
@[expose] public section

namespace KiwiLean.Wave54_6

variable {α : Type*} [DecidableEq α]

/-- At each position, any two distinct legal moves remain legal after deleting the other. -/
def Persistent (legal : Finset α → α → Prop) : Prop :=
  ∀ s u v, legal s u → legal s v → u ≠ v → legal (s.erase v) u

/-- A legal move must be present in the position, and the value maximizes reward minus
the value of the position after the move. -/
structure IsValue (legal : Finset α → α → Prop) (w : α → ℝ)
    (F : Finset α → ℝ) : Prop where
  mem : ∀ s u, legal s u → u ∈ s
  lower : ∀ s u, legal s u → w u - F (s.erase u) ≤ F s
  attained : ∀ s, s.Nonempty → ∃ v, legal s v ∧ F s = w v - F (s.erase v)

/-- Exact upper and lower bounds on the sum of neighboring position values. -/
theorem value_bounds {legal : Finset α → α → Prop} {w : α → ℝ} {M : ℝ}
    {F : Finset α → ℝ} (hp : Persistent legal) (hv : IsValue legal w F)
    (hw : ∀ u, w u ≤ M) :
    ∀ s u, legal s u → w u ≤ F s + F (s.erase u) ∧
      F s + F (s.erase u) ≤ 2 * M - w u := by
  have upper : ∀ n : ℕ, ∀ s : Finset α, s.card = n →
      ∀ u, legal s u → F s + F (s.erase u) ≤ 2 * M - w u := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro s hs u hu
      have hum := hv.mem s u hu
      obtain ⟨v, hvl, hopt⟩ := hv.attained s ⟨u, hum⟩
      by_cases huv : u = v
      · subst v
        linarith [hw u]
      · have hu' := hp s u v hu hvl huv
        have hv' := hp s v u hvl hu (Ne.symm huv)
        have hcard : (s.erase u).card < n := by
          rw [← hs]
          exact Finset.card_erase_lt_of_mem hum
        have hstep := ih (s.erase u).card hcard (s.erase u) rfl v hv'
        have hlow := hv.lower (s.erase v) u hu'
        have he : (s.erase v).erase u = (s.erase u).erase v := by
          ext x
          simp only [Finset.mem_erase, and_left_comm]
        rw [he] at hlow
        linarith
  intro s u hu
  exact ⟨by linarith [hv.lower s u hu], upper s.card s rfl u hu⟩

/-- Every legal move with maximum possible reward is optimal. -/
theorem greedy {legal : Finset α → α → Prop} {w : α → ℝ} {M : ℝ}
    {F : Finset α → ℝ} (hp : Persistent legal) (hv : IsValue legal w F)
    (hw : ∀ u, w u ≤ M) {s u} (hu : legal s u) (hmax : w u = M) :
    F s = w u - F (s.erase u) := by
  obtain ⟨hl, hh⟩ := value_bounds hp hv hw s u hu
  linarith

/-- The finite minimax recurrence, using zero if no move is available. -/
noncomputable def minimax (legal : Finset α → α → Prop) [∀ s u, Decidable (legal s u)]
    (w : α → ℝ) (s : Finset α) : ℝ :=
  let moves := s.attach.filter fun (u : {x // x ∈ s}) => legal s u
  if h : moves.Nonempty then
    (moves.image fun (u : {x // x ∈ s}) => w u - minimax legal w (s.erase u)).max' (h.image _)
  else 0
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem u.property

theorem minimax_isValue (legal : Finset α → α → Prop) [∀ s u, Decidable (legal s u)]
    (hl : ∀ s u, legal s u → u ∈ s)
    (hn : ∀ s, s.Nonempty → ∃ u, legal s u)
    (w : α → ℝ) : IsValue legal w (minimax legal w) := by
  refine ⟨hl, ?_, ?_⟩
  · intro s u hu
    have hu' : (⟨u, hl s u hu⟩ : {x // x ∈ s}) ∈
        s.attach.filter (fun (v : {x // x ∈ s}) => legal s v) := by simp [hu]
    conv_rhs => rw [minimax.eq_1]
    have hne : (s.attach.filter (fun (v : {x // x ∈ s}) => legal s v)).Nonempty := ⟨_, hu'⟩
    let moves := s.attach.filter fun (v : {x // x ∈ s}) => legal s v
    let score : {x // x ∈ s} → ℝ := fun x => w x - minimax legal w (s.erase x)
    change _ ≤ (if h' : moves.Nonempty then (moves.image score).max' (h'.image score) else 0)
    have h : moves.Nonempty := hne
    rw [dite_eq_left h]
    exact Finset.le_max' (moves.image score) (score ⟨u, hl s u hu⟩)
      (Finset.mem_image_of_mem score hu')
  · intro s hs
    obtain ⟨u, hu⟩ := hn s hs
    let moves := s.attach.filter fun (u : {x // x ∈ s}) => legal s u
    let score : {x // x ∈ s} → ℝ := fun x => w x - minimax legal w (s.erase x)
    have h : moves.Nonempty := ⟨⟨u, hl s u hu⟩, by simp [moves, hu]⟩
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp (Finset.max'_mem (moves.image score) (h.image score))
    refine ⟨v, (Finset.mem_filter.mp hv).2, ?_⟩
    rw [minimax.eq_1]
    change (if h' : moves.Nonempty then (moves.image score).max' (h'.image score) else 0) = _
    simp only [dite_eq_left h]
    exact he.symm

section ConvexGame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The legal points are the extreme points of the current convex hull. -/
def exposed (s : Finset E) (u : E) : Prop :=
  u ∈ (convexHull ℝ (↑s : Set E)).extremePoints ℝ

omit [DecidableEq E] in
theorem exposed_mem {s : Finset E} {u : E} (hu : exposed s u) : u ∈ s :=
  extremePoints_convexHull_subset hu

theorem exposed_persistent : Persistent (exposed (E := E)) := by
  intro s u v hu _ huv
  exact inter_extremePoints_subset_extremePoints_of_subset
    (convexHull_mono (Finset.erase_subset v s))
    ⟨subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨huv, exposed_mem hu⟩), hu⟩

omit [DecidableEq E] in
theorem exists_exposed (s : Finset E) (hs : s.Nonempty) : ∃ u, exposed s u :=
  (s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).extremePoints_nonempty
    (hs.to_set.mono (subset_convexHull ℝ (↑s : Set E)))

/-- The score-difference value of the convex-hull removal game. -/
noncomputable def convexValue (w : E → ℝ) (s : Finset E) : ℝ := by
  classical
  exact minimax exposed w s

/-- Wave 54.6: taking an exposed point with the largest allowed reward is optimal
in the finite convex-hull removal game. -/
theorem exposed_maximum_reward_optimal (w : E → ℝ) {M : ℝ}
    (hw : ∀ u, w u ≤ M) {s u} (hu : exposed s u) (hmax : w u = M) :
    convexValue w s = w u - convexValue w (s.erase u) := by
  classical
  exact greedy exposed_persistent (minimax_isValue exposed (fun _ _ h => exposed_mem h)
    exists_exposed w) hw hu hmax

/-- The original binary reward version: every currently exposed red point is optimal. -/
theorem every_exposed_red_is_optimal (red : E → Bool) {s : Finset E} {u : E}
    (hu : exposed s u) (hr : red u = true) :
    convexValue (fun v => if red v then 1 else 0) s =
      1 - convexValue (fun v => if red v then 1 else 0) (s.erase u) := by
  let w : E → ℝ := fun v => if red v then 1 else 0
  have hw (v) : w v ≤ 1 := by cases hv : red v <;> simp [w, hv]
  have hmax : w u = 1 := by simp [w, hr]
  simpa only [w, hr, ite_true] using exposed_maximum_reward_optimal w hw hu hmax

/-- Convert score difference to the next player's own reward. -/
noncomputable def ownRewardValue (w : E → ℝ) (s : Finset E) : ℝ :=
  (convexValue w s + ∑ v ∈ s, w v) / 2

/-- The opponent receives their guaranteed reward from the residual position;
the mover gets the rest plus the reward for the chosen point. -/
theorem exposed_maximum_own_reward_optimal (w : E → ℝ) {M : ℝ}
    (hw : ∀ u, w u ≤ M) {s u} (hu : exposed s u) (hmax : w u = M) :
    ownRewardValue w s = w u + (∑ v ∈ s.erase u, w v) - ownRewardValue w (s.erase u) := by
  have hs := Finset.sum_erase_add s w (exposed_mem hu)
  have hv := exposed_maximum_reward_optimal w hw hu hmax
  unfold ownRewardValue
  linarith

end ConvexGame

#print axioms value_bounds
#print axioms greedy
#print axioms minimax_isValue
#print axioms exposed_maximum_reward_optimal
#print axioms every_exposed_red_is_optimal
#print axioms exposed_maximum_own_reward_optimal

end KiwiLean.Wave54_6
