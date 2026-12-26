import KiwiLean.S0047.FiniteTripleLayout

/-! Twisted transfer with the first three columns separated from the lower band at height three. -/
namespace KiwiLean.S0047.FiniteCore.TripleCap
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive ShortTail YoungDiagram ColumnLR Contraction Shape Finset Twist
set_option maxHeartbeats 1500000


structure Cap (i : Fin 55) (ds : List ℕ) (a b r : ℕ) : Prop where
  size : ds.sum + (a+b+r) = i.val+10
  tall : ds.length < a
  exists_blocks : ∃ (t u : List ℕ) (c d : ℕ), 3 ≤ c ∧ t.length = 3 ∧ t++u = finiteSourceRows i ∧
    Frame.Ordered t ∧ Frame.Ordered u ∧ (∀ j ∈ u, j ≤ 3) ∧
    Packet 64 c d t ds ∧ Lower u (a::b::List.replicate r 1)

theorem realize {i : Fin 55} {ds : List ℕ} {a b r w : ℕ} (H : Cap i ds a b r)
    (fit : r ≤ w) (V : ℕ → Fin (w+2) → ℕ) (bits : ∀ j k, V j k ≤ 1) (counts : Counts V 0 ds) :
    Both (finiteSource i) (layout (fun j => blockLoad V 0 ds.length j+
      slimBottom (w:=w) a b r j)).transpose := by
  have K : Band i ds a (b::List.replicate r 1) := by
    refine ⟨?_,H.tall,H.exists_blocks⟩
    simp [List.sum_replicate]
    have := H.size
    omega
  exact K.realize (lower_layout fit) V bits counts

#print axioms realize

end
end KiwiLean.S0047.FiniteCore.TripleCap
