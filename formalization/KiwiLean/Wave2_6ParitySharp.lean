module

public import KiwiLean.Wave2_6ParityFour
public import KiwiLean.Wave2_6ParityFive

/-! The sharp parity upper bound for five nonvertex lattice points. -/

@[expose] public section
namespace KiwiLean.Wave2_6

/-- The all-dimensional midpoint bound with five exceptional points. -/
theorem vertex_card_le_sharp {d : ℕ} {V X : Finset (LatticePoint d)}
    (hX : X.card = 5) (hmid : MidpointClosed V X) (hdis : Disjoint V X) :
    V.card ≤ 2^(d+1)+5 := by
  have hmax := Finset.card_image_le (s := X) (f := paritySignature)
  rcases (show (X.image paritySignature).card ≤ 3 ∨
      (X.image paritySignature).card = 4 ∨ (X.image paritySignature).card = 5 by omega) with
    hfew | hfour | hfive
  · exact vertex_card_le_sharp_of_le_three_parities hX hmid hfew
  · exact vertex_card_le_sharp_of_four_parities hX hmid hdis hfour
  · exact vertex_card_le_sharp_of_five_parities hX hmid hdis hfive

/-- The sharp bound on the number of vertices of a lattice polytope with
exactly five nonvertex lattice points. No full-dimensionality hypothesis is used. -/
theorem lattice_polytope_vertex_card_le_sharp {d : ℕ} (V X : Finset (LatticePoint d))
    (hX : X.card = 5) (hdis : Disjoint V X)
    (hext : (convexHull ℝ (latticeEmbed '' (V : Set (LatticePoint d)))).extremePoints ℝ =
      latticeEmbed '' (V : Set (LatticePoint d)))
    (hlat : ∀ z, latticeEmbed z ∈ convexHull ℝ (latticeEmbed '' (V : Set (LatticePoint d))) ↔
      z ∈ V ∨ z ∈ X) :
    V.card ≤ 2^(d+1)+5 :=
  vertex_card_le_sharp hX
    (midpointClosed_of_convex V X (convex_convexHull ℝ _) hext hlat) hdis

#print axioms vertex_card_le_sharp
#print axioms lattice_polytope_vertex_card_le_sharp

end KiwiLean.Wave2_6
