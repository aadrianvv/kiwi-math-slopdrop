import KiwiLean.P9a.LatticePoly
import KiwiLean.Wave2_6Parity

/-! A direct parity bound for total lattice points. This includes the case
of zero nonvertices, without invoking a separate Helly theorem. -/
namespace KiwiLean.P9a
open Wave2_6 Finset
noncomputable section

variable {d : ℕ}

private theorem Poly.class_bound (P : Poly d) (r : ParitySignature d) :
    (parityClass P.pts r).card ≤ P.extra + 1 := by
  let S := parityClass P.pts r
  let X := P.pts \ P.vertices
  have hx : X.card = P.extra := card_sdiff_of_subset P.vertices_sub
  have hlat (z) : latticeEmbed z ∈ P.hull ↔ z ∈ P.vertices ∨ z ∈ X := by
    change standardLattice z ∈ P.hull ↔ _
    rw [P.mem_hull, show X = P.pts \ P.vertices from rfl, mem_sdiff]
    by_cases h : z ∈ P.vertices
    · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ P.vertices_sub h⟩
    exact ⟨fun hz ↦ Or.inr ⟨hz, h⟩, fun hh ↦ hh.elim (fun h' ↦ (h h').elim) And.left⟩
  have hm := midpointClosed_of_convex P.vertices X P.convex P.extreme_eq hlat
  have hs {z} (hz : z ∈ S) : z ∈ P.pts ∧ paritySignature z = r := mem_filter.mp hz
  have hmem {z} (hz : z ∈ S) : z ∈ P.vertices ∨ z ∈ X :=
    (hlat z).mp ((P.mem_hull z).mpr (hs hz).1)
  change S.card ≤ P.extra + 1
  rcases S.eq_empty_or_nonempty with h | ⟨a, ha⟩
  · simp [h]
  have hp {z} (hz : z ∈ S.erase a) : paritySignature a = paritySignature z :=
    (hs ha).2.trans (hs (mem_of_mem_erase hz)).2.symm
  have hbound : (S.erase a).card ≤ X.card := by
    apply card_le_card_of_injOn (latticeMidpoint a)
    · exact fun _ hz ↦ hm (hmem ha) (hmem (mem_of_mem_erase hz))
        (ne_of_mem_erase hz).symm (hp hz)
    exact fun _ hu _ hv he ↦ half_sum_injective (hp hu) (hp hv) he
  rw [card_erase_of_mem ha, hx] at hbound
  omega

/-- All lattice points in each parity class, except one, inject into the
nonvertices by taking midpoints with the reserved point. -/
theorem Poly.parity (P : Poly d) : P.pts.card ≤ 2 ^ d * (P.extra + 1) := by
  rw [vertex_card_eq_sum_classes P.pts]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun r _ ↦ P.class_bound r)
  simpa [Fintype.card_fun, ZMod.card] using h

theorem linear_helly (d k : ℕ) :
    IsHellyBound (@standardLattice d) k (2 ^ d * (k + 1)) := by
  apply helly_of_poly
  intro P hp
  exact (card_le_card P.vertices_sub).trans
    (P.parity.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hp _)))

#print axioms Poly.parity
#print axioms linear_helly
end
end KiwiLean.P9a
