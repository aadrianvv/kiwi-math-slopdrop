import KiwiLean.R420.CircuitInteriorGeometry

/-! # Exact gain and loss of *all* actual faces at a transverse flip

For every sufficiently small positive distance along a fixed transverse
direction the two feasible-basis complexes have, in ambient coordinates,
the stated finite set differences. The conclusion includes singleton changes,
since faces live in the common ambient set without creating ghost vertices.
-/
noncomputable section
namespace KiwiLean.R420.DualPivot
open Module Filter
open scoped Topology
set_option autoImplicit false
variable {V : Type*} [DecidableEq V] [Fintype V] {d : ℕ} {θ : Fin d→V→ℝ}
    {C : Finset V} {c t b : V→ℝ} {w : V}
local notation "H" => (Submodule.span ℝ (Set.range θ))
local notation "N" => Nodes H t

def rawFaces (R : RowFrame H d) (u : V→ℝ) : Finset (Finset V) := by
  classical
  exact Finset.univ.filter (basisFace R u)

omit [DecidableEq V] in
theorem mem_rawFaces (R : RowFrame H d) (u : V→ℝ) (S : Finset V) :
    S∈rawFaces R u ↔ basisFace R u S := by
  classical
  simp [rawFaces]

theorem actual_face_exchange (R : RowFrame H d) (size : C.card=d+1)
    (circ : Wall.NormalizedRelation θ C w c)
    (sing : N) (tightC : active t sing.val=C)
    (simple : ∀z : N,z≠sing → (active t z.val).card=d) (dir : 0<Wall.value c b) :
    ∀ᶠ h : ℝ in 𝓝 0, 0<h →
      let G := rawFaces R (t+h • b)
      let L := rawFaces R (t+h • (-b))
      G\L=(C.powerset.filter (fun S=>minusPart C c⊆S)).erase C ∧
      L\G=(C.powerset.filter (fun S=>plusPart C c⊆S)).erase C := by
  classical
  let D := minusPart C c
  let M := plusPart C c
  let O := exteriorFacets t sing
  have fit := R.circuit_delete size
  have partition := (sign_parts circ fit).1
  obtain ⟨avoidD,avoidM⟩ := true_exterior_avoids circ fit sing tightC
  have negdir : Wall.value c (-b) = -Wall.value c b := by simp [Wall.value,Finset.sum_neg_distrib]
  filter_upwards [chamber_at_circuit R size circ sing tightC simple b,
     chamber_at_circuit R size circ sing tightC simple (-b)] with h plus minus
  intro hp
  have flags {j : V} (jc : j∈C) :
      (0≤h*(Wall.value c b/c j) ↔ 0<c j) ∧ (0≤h*(Wall.value c (-b)/c j) ↔ c j<0) := by
    rw [negdir]
    rcases lt_or_gt_of_ne ((Wall.support_exact circ fit j).mpr jc) with neg|pos
    · exact ⟨iff_of_false (mul_neg_of_pos_of_neg hp (div_neg_of_pos_of_neg dir neg)).not_ge neg.not_gt,
        iff_of_true (mul_pos hp (div_pos_of_neg_of_neg (neg_neg_of_pos dir) neg)).le neg⟩
    exact ⟨iff_of_true (mul_pos hp (div_pos dir pos)).le pos,
      iff_of_false (mul_neg_of_pos_of_neg hp (div_neg_of_neg_of_pos (neg_neg_of_pos dir) pos)).not_ge pos.not_gt⟩
  let G := rawFaces R (t+h • b)
  let L := rawFaces R (t+h • (-b))
  have g (S : Finset V) : S∈G ↔ Wall.faceOf (O∪M.image (fun j=>C.erase j)) S := by
    rw [mem_rawFaces]
    apply basisFace_of_table R size sing simple M (Finset.filter_subset _ _)
    intro F
    rw [plus]
    constructor
    · rintro (a|⟨j,jc,eq,flag⟩)
      · exact .inl a
      exact .inr ⟨j,Finset.mem_filter.mpr ⟨jc,(flags jc).1.mp flag⟩,eq⟩
    rintro (a|⟨j,jM,eq⟩)
    · exact .inl a
    obtain ⟨jc,p⟩ := Finset.mem_filter.mp jM
    exact .inr ⟨j,jc,eq,(flags jc).1.mpr p⟩
  have l (S : Finset V) : S∈L ↔ Wall.faceOf (O∪D.image (fun j=>C.erase j)) S := by
    rw [mem_rawFaces]
    apply basisFace_of_table R size sing simple D (Finset.filter_subset _ _)
    intro F
    rw [minus]
    constructor
    · rintro (a|⟨j,jc,eq,flag⟩)
      · exact .inl a
      exact .inr ⟨j,Finset.mem_filter.mpr ⟨jc,(flags jc).2.mp flag⟩,eq⟩
    rintro (a|⟨j,jD,eq⟩)
    · exact .inl a
    obtain ⟨jc,p⟩ := Finset.mem_filter.mp jD
    exact .inr ⟨j,jc,eq,(flags jc).2.mpr p⟩
  exact Wall.circuit_face_difference partition O avoidD avoidM G L g l

#print axioms actual_face_exchange
end KiwiLean.R420.DualPivot
