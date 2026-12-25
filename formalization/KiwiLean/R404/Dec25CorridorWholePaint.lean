import KiwiLean.R404.Dec25CorridorPaintedDomain

/-! Away from the finitely many outer-radius tangencies the clipped
paint patches are either whole squares or empty. Positive separation
also keeps distinct complete patches a full lattice edge apart.
Thus their deterministic incidences do not fluctuate just because a
mesh is refined. No probabilistic input is needed here. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set

theorem box_full_or_miss (c i:Site)(r t:ℕ)
    (away:latticeDist c i+r≤t ∨ t+r<latticeDist c i):
    boxAround i r ⊆ boxAround c t ∨ Disjoint (boxAround c t) (boxAround i r):=by
  rcases away with inside|outside
  · exact .inl fun z hit=>(latticeDist_triangle c i z).trans
      ((Nat.add_le_add (le_refl _) (show latticeDist i z≤r from hit)).trans inside)
  · apply Or.inr
    apply disjoint_left.mpr
    intro z low near
    have H:=latticeDist_triangle c z i
    rw [latticeDist_comm z i] at H
    exact outside.not_ge (H.trans (Nat.add_le_add (show latticeDist c z≤t from low)
      (show latticeDist i z≤r from near)))

theorem annular_piece_whole_or_empty (A:Finset Site)(c:Site)(i:A)(r s t:ℕ)
    (inner:s+r<latticeDist c i.val)
    (away:latticeDist c i.val+r≤t ∨ t+r<latticeDist c i.val):
    clippedPieces A r (boxAround c t \ boxAround c s) i=boxAround i.val r ∨
    clippedPieces A r (boxAround c t \ boxAround c s) i=∅:=by
  obtain inside|outside:=box_full_or_miss c i.val r t away
  · apply Or.inl
    apply Set.Subset.antisymm inter_subset_right
    intro x h
    refine ⟨⟨inside h,?_⟩,h⟩
    intro hit
    have H:=latticeDist_triangle c x i.val
    rw [latticeDist_comm x i.val] at H
    exact inner.not_ge (H.trans (Nat.add_le_add (show latticeDist c x≤s from hit)
      (show latticeDist i.val x≤r from h)))
  · apply Or.inr
    apply eq_empty_iff_forall_notMem.mpr
    intro z h
    exact disjoint_left.mp outside h.1.1 h.2

theorem separate_paint_shoulders (i j:Site)(r:ℕ)(apart:2*r+1<latticeDist i j):
    ∀ x∈boxAround i r, ∀z∈boxAround j r, ¬adjacent x z:=by
  intro x hx z hz edge
  have H:=latticeDist_triangle i x j
  have G:=latticeDist_triangle x z j
  rw [latticeDist_comm z j] at G
  have px:=adjacent_latticeDist_le_one edge
  change latticeDist i x≤r at hx
  change latticeDist j z≤r at hz
  omega

#print axioms annular_piece_whole_or_empty
#print axioms separate_paint_shoulders
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
end
