import KiwiLean.Wave32_6SteinerSupport.TreewidthExact

namespace KiwiLean.Wave32_6

universe u

theorem wave32_6_ranked_closure {P B : Type u} [DecidableEq P] [DecidableEq B]
    [Fintype P] [Fintype B] (D : TripleSystem P B) (hv : 3 ≤ Fintype.card P) :
    psdNumber D.graph = Fintype.card P - 2 ∧
    HasFiniteTreewidth D.graph (Fintype.card P - 2) := by
  exact ⟨D.psd_exact hv, D.treewidth_exact hv⟩

#print axioms wave32_6_ranked_closure

end KiwiLean.Wave32_6
