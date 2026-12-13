module

public import KiwiLean.P6a.GraphEntropyBasic

/-! Ordered induced paths of length two in the complement graph. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset

variable {V : Type} [Fintype V]

/-- An adjacent pair with a common nonneighbor, counted in both orders. -/
noncomputable def badPaths (G : SimpleGraph V) : Finset (V × V × V) := by
  classical
  exact univ.filter (fun ijk => G.Adj ijk.1 ijk.2.1 ∧
    ¬ G.Adj ijk.1 ijk.2.2 ∧ ¬ G.Adj ijk.2.1 ijk.2.2)

@[simp] theorem mem_badPaths {G : SimpleGraph V} {t : V × V × V} :
    t ∈ badPaths G ↔ G.Adj t.1 t.2.1 ∧ ¬ G.Adj t.1 t.2.2 ∧ ¬ G.Adj t.2.1 t.2.2 := by
  classical
  simp [badPaths]

end KiwiLean.P6a
