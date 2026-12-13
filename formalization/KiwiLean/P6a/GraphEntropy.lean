module

public import KiwiLean.P6a.GraphEntropyLaw
public import KiwiLean.P6a.Dual

/-! The density bound for the uniform graph entropy. -/
@[expose] public section
namespace KiwiLean.P6a

/-- Every positive vector satisfying the clique inequalities has normalized
negative log product at least the entropy profile of the nonadjacency density. -/
theorem sum_log_le {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {h : ℝ → ℝ} (p : Scalar.Profile h) {G : SimpleGraph V} [DecidableRel G.Adj]
    {z : V → ℝ} (hz : ∀ i, 0 < z i) (hf : Feasible G z) :
    ∑ i, Real.log (z i) ≤ -(Fintype.card V : ℝ) * h (density G) := by
  obtain ⟨x, w, l⟩ := exists_tightLaw G
  exact (l.optimal hz hf).trans (l.sum_log p)

end KiwiLean.P6a
