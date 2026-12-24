import KiwiLean.R412.SectorForest
import KiwiLean.R412.IntervalPoints

/-!
# R412: choose a nonterminal end consistently

The used graph is connected and has at least two edges. Each
edge has at least one incident vertex of degree at least two.
Choose that end as the start of the final course. This must be
done after replacing discarded short edges by stubs.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y C : Type*} [MetricSpace Y]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {e f k : E} {A S : Finset E}
  {u v : V} {s t : ℝ} {a b : Y}

def meets (H : Diagram V E) (e : E) (u : V) :=
  H.src e = u ∨ H.dst e = u

def junction (H : Diagram V E) (u : V) :=
  ∃ e f, e ≠ f ∧ H.meets e u ∧ H.meets f u

theorem junction_of {u : V} (he : H.meets e u) (hf : H.meets f u) (hn : e ≠ f) :
    H.junction u := ⟨e,f,hn,he,hf⟩

theorem junction_end [Fintype E] (hc : H.Whole) (hn : 2 ≤ Fintype.card E) (e : E) :
    H.junction (H.src e) ∨ H.junction (H.dst e) := by
  by_contra! h
  have hh (f : E) (hne : e ≠ f) {u : V} (hf : H.meets f u) : ¬ H.meets e u := by
    rintro (rfl|rfl)
    · exact h.1 (junction_of (.inl rfl) hf hne)
    exact h.2 (junction_of (.inr rfl) hf hne)
  have hk : H.Stable univ (H.meets e) := by
    intro f _
    rcases eq_or_ne e f with rfl|hne
    · exact iff_of_true (.inl rfl) (.inr rfl)
    exact iff_of_false (hh _ hne (.inl rfl)) (hh _ hne (.inr rfl))
  have : Nontrivial E := Fintype.one_lt_card_iff_nontrivial.mp hn
  obtain ⟨f,hf⟩ := exists_ne e
  exact hh f hf.symm (.inl rfl)
    ((hc (H.src e) (H.src f) (H.meets e) hk).mp (.inl rfl))

def turnAtLeaf (H : Diagram V E) (e : E) := decide (¬ H.junction (H.src e))

theorem turn_meets (b : E → Bool) : (H.turn b).meets e u ↔ H.meets e u := by
  cases h : b e <;> simp [turn,meets,h,or_comm]

theorem turn_junction (b : E → Bool) : (H.turn b).junction u ↔ H.junction u := by
  simp only [junction,turn_meets]

theorem turn_linked (b : E → Bool) : (H.turn b).Linked A u v ↔ H.Linked A u v := by
  have hs (P : V → Prop) : (H.turn b).Stable A P ↔ H.Stable A P := by
    unfold Stable
    refine forall_congr' fun f => forall_congr' fun _ => ?_
    cases h : b f <;> simp [turn,h,iff_comm]
  unfold Linked
  simp only [hs]

theorem turn_whole [Fintype E] (b : E → Bool) (hc : H.Whole) : (H.turn b).Whole :=
  fun _ _ => (turn_linked b).mpr (hc _ _)

theorem turn_first [Fintype E] (hc : H.Whole) (hn : 2 ≤ Fintype.card E) (e : E) :
    (H.turn H.turnAtLeaf).junction ((H.turn H.turnAtLeaf).src e) := by
  rw [turn_junction]
  by_cases hu : H.junction (H.src e)
  · simp [turn,turnAtLeaf,hu]
  simpa [turn,turnAtLeaf,hu] using (junction_end hc hn e).resolve_left hu

end Diagram
end KiwiLean.R412.Routing
