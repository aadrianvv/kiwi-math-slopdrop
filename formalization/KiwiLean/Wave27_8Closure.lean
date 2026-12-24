import KiwiLean.Wave27_8PartialCube

namespace KiwiLean.Wave27_8

theorem connected_of_rootMedian {V : Type*} {G : SimpleGraph V} {o : V}
    (hm : ∀ x y, ∃! m, RootMedian G o x y m) : G.Connected := by
  have ho (x : V) : G.Reachable o x := by
    by_cases hx : x = o
    · subst x
      exact SimpleGraph.Reachable.refl _
    by_contra h
    have hzero : G.dist o x = 0 := G.dist_eq_zero_of_not_reachable h
    have hzero' : G.dist x o = 0 := by rw [G.dist_comm]; exact hzero
    obtain ⟨m, _, hu⟩ := hm o x
    have hoMed : RootMedian G o o x o := by
      simp [RootMedian, hzero]
    have hxMed : RootMedian G o o x x := by
      simp [RootMedian, hzero, hzero']
    have hom : o = m := hu o hoMed
    have hxm : x = m := hu x hxMed
    exact hx (hxm.trans hom.symm)
  exact (SimpleGraph.connected_iff_exists_forall_reachable G).mpr ⟨o, ho⟩

theorem wave27_8_ranked_closure {V : Type*} [Fintype V] {G : SimpleGraph V} {o : V}
    (hm : ∀ x y, ∃! m, RootMedian G o x y m) (hK : NoK23 G) :
    ∃ f : V ↪ (V → Bool), ∀ x y, G.dist x y = hammingDist (f x) (f y) := by
  classical
  exact partial_cube_embedding (connected_of_rootMedian hm) hm hK

#print axioms connected_of_rootMedian
#print axioms wave27_8_ranked_closure

end KiwiLean.Wave27_8
