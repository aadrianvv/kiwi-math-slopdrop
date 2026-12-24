import KiwiLean.Wave22_7

namespace KiwiLean.Wave22_7

theorem wave22_7_ranked_closure {V : Type*} {G : SimpleGraph V} {C : Set V}
    (hc : G.Connected) {r : V} (hr : Medico G r)
    (hne : C.Nonempty) (hC : Convex G C) :
    ∃ g : C, (∀ x : C, G.dist r g ≤ G.dist r x) ∧
      (∀ x : C, G.dist r x ≤ G.dist r g → x = g) ∧
      (∀ x : C, Between G r g x) ∧ Medico (G.induce C) g ∧
      ∀ x y z : C, Median (G.induce C) g x y z ↔ Median G r x y z :=
  convex_medico_projection hc hr hne hC

#print axioms wave22_7_ranked_closure

end KiwiLean.Wave22_7
