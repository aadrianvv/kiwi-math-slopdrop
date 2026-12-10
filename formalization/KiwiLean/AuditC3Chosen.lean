module

public import Mathlib.Combinatorics.SimpleGraph.Basic

/-! The comparison event for a vertex to maximize some closed neighborhood. -/

@[expose] public section
namespace KiwiLean.AuditC3

/-- The flags record which labels are strictly below the label at `v`. -/
def chosenByFlags {V : Type*} (G : SimpleGraph V) (v : V) (w : V → Bool) : Prop :=
  ∃ u : V, (u = v ∨ G.Adj v u) ∧ ∀ z : V, (z = u ∨ G.Adj u z) → z ≠ v → w z = true

theorem chosenByFlags_congr {V : Type*} {G : SimpleGraph V} {v : V} {w w' : V → Bool}
    (h : ∀ u ≠ v, w u = w' u) : chosenByFlags G v w ↔ chosenByFlags G v w' := by
  unfold chosenByFlags
  constructor <;> rintro ⟨u, hu, hwin⟩
  · exact ⟨u, hu, fun z hz hne => (h z hne).symm ▸ hwin z hz hne⟩
  · exact ⟨u, hu, fun z hz hne => (h z hne) ▸ hwin z hz hne⟩

end KiwiLean.AuditC3
