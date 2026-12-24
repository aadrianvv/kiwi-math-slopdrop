import KiwiLean.S0047.SlonimLocalPair
/-! Genuine selected subspace of the staircase tabloid module. A surviving
matrix entry forces every chosen bottom label onto the other top group.
Otherwise the Ferrers incidence is zero, while in the containment case the
literal alternating/low-color obstruction makes the full block sum zero. -/
namespace KiwiLean.S0047.Slonim
noncomputable section
open OAI.Saxl

def selectedAtom (m j : ℕ) (x : TSpace m) : Prop :=
  ∃ (B T : Set (Fin (staircase m).card)) (u : Fin j ↪ Fin (staircase m).card),
    Set.range u ⊆ B ∧
    (∀ g : Equiv.Perm (Fin (staircase m).card), x.val (orbitColorWord m g) ≠ 0 →
      ∀ i, (i∈B → m≤(color m g i).val+j) ∧ (i∉T → j≤(color m g i).val)) ∧
    (∀ i k, i≠k → (tabloidOrbit m).toRepresentation (Equiv.swap (u i) (u k)) x= -x) ∧
    (∀ v : Fin j ↪ Fin (staircase m).card, Set.range v⊆T → x∈lowTop v)

def selectedSpace (m j : ℕ) := Submodule.span ℂ {x : TSpace m | selectedAtom m j x}

theorem atom_orthogonal {m j : ℕ} (x y : TSpace m) (hx : selectedAtom m j x) (hy : selectedAtom m j y) :
    cross m x y=0 := by
  obtain ⟨B,T,u,hu,hX,hA,_⟩ := hx
  obtain ⟨B',T',u',_,hY,_,hL⟩ := hy
  by_cases hh : Set.range u⊆T'
  · exact cross_lowTop u x y hA (hL u hh)
  · obtain ⟨i,hi,ht⟩ : ∃ i, i∈Set.range u ∧ i∉T' := by
      by_contra he; push Not at he; exact hh he
    apply allocation_pair_zero
    intro g k xg yk
    have H := (hX g xg i).1 (hu hi); have K := (hY k yk i).2 ht
    exact ⟨i,by omega⟩

theorem selected_orthogonal {m j : ℕ} (x y : TSpace m) (hx : x∈selectedSpace m j) (hy : y∈selectedSpace m j) :
    cross m x y=0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact atom_orthogonal x y hx hy
    | zero => exact cross_zero_right x
    | add a b _ _ ha hb => rw [cross_add_right,ha,hb,add_zero]
    | smul c a _ ha => rw [cross_smul_right,ha,mul_zero]
  | zero => exact cross_zero_left y
  | add a b _ _ ha hb => rw [cross_add_left,ha,hb,add_zero]
  | smul c a _ ha => rw [cross_smul_left,ha,mul_zero]

theorem signed_cyclic_of_selected (m j : ℕ) {μ : YoungDiagram} (t : Tableau (staircase m).card μ)
    (f : Representation.IntertwiningMap (spechtRep t) (signTwist (tabloidOrbit m).toRepresentation))
    (z : Specht t) (hz : f z≠0) (hS : f z∈selectedSpace m j) :
    HasSignedCyclic t true ∧ HasSignedCyclic t false := by
  apply signed_cyclic_of_orthogonal t ((embedding m).comp f) z
  · intro he; apply hz
    exact embedding_injective m ((Subtype.ext he).trans (map_zero (embedding m)).symm)
  · exact selected_orthogonal _ _ hS hS

#print axioms atom_orthogonal
#print axioms selected_orthogonal
#print axioms signed_cyclic_of_selected
end
end KiwiLean.S0047.Slonim
