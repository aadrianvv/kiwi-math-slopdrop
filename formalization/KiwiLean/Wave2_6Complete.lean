module

public import KiwiLean.Wave2_6Exact
public import KiwiLean.Wave2_6Attainable
public import KiwiLean.Wave2_6ThreeFew
public import KiwiLean.Wave2_6ThreeFour
public import KiwiLean.Wave2_6

/-! All retained dimensions of the five-point lattice Helly theorem. -/
public section
namespace KiwiLean.Wave2_6

theorem vertex_card_le_eighteen {V X : Finset (LatticePoint 3)}
    (hX : X.card = 5) (hmid : MidpointClosed V X) (hdis : Disjoint V X) : V.card ≤ 18 := by
  have h := Finset.card_image_le (f := paritySignature) (s := X)
  rw [hX] at h
  by_cases hfew : (X.image paritySignature).card ≤ 3
  · exact vertex_card_le_eighteen_of_le_three_parities hX hmid hdis hfew
  by_cases hfour : (X.image paritySignature).card = 4
  · exact vertex_three_le_eighteen_of_four_parities hX hmid hdis hfour
  · exact vertex_card_le_eighteen_of_five_parities hX hmid hdis (by omega)

/-- In dimension three the least finite-family Helly bound and the greatest
attainable vertex count for five nonvertices are both eighteen. -/
theorem quantitative_helly_and_polytope_three :
    IsLeast {t : ℕ | IsHellyBound (@standardLattice 3) 5 t} 18 ∧
    IsGreatest (attainableVertexCounts 3 5) 18 := by
  refine ⟨⟨hellyBound_of_midpointBound (fun _ _ hx hd hm => vertex_card_le_eighteen hx hm hd),
    fun _ ht => helly_three_lower ht⟩, ?_⟩
  exact isGreatest_attainableVertexCounts_of_midpoint_bound eighteen_mem_attainable_three
    (fun _ _ hx hm hd => vertex_card_le_eighteen hx hm hd)

/-- Exact retained result. The first bound quantifies over finite families
of arbitrary convex sets. The second maximum quantifies over actual lattice polytopes. -/
theorem five_point_lattice_helly {d : ℕ} (hd : 3 ≤ d) :
    let m := if d = 3 then 18 else 2^(d+1)+5
    IsLeast {t : ℕ | IsHellyBound (@standardLattice d) 5 t} m ∧
    IsGreatest (attainableVertexCounts d 5) m := by
  by_cases h : d = 3
  · subst d
    exact quantitative_helly_and_polytope_three
  · simp only [h, ite_false]
    have h4 : 4 ≤ d := by omega
    refine ⟨quantitative_helly_five_of_four_le h4, ?_⟩
    exact isGreatest_attainableVertexCounts_of_midpoint_bound (pow_add_five_mem_attainable_of_four_le h4)
      (fun _ _ hx hm hdis => vertex_card_le_sharp hx hm hdis)

#print axioms vertex_card_le_eighteen
#print axioms quantitative_helly_and_polytope_three
#print axioms five_point_lattice_helly
end KiwiLean.Wave2_6
