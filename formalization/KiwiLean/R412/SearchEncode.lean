import KiwiLean.R412.ShapeSearch

/-!
# R412: the exact encoding of the geometric guesses

`ShapeSearch` enumerates endpoint tables, two masks, a level, a
bounded distortion and three maps from the standard finite label
types. The actual geometric preprocessing instead uses arbitrary
finite vertex/edge types and dependent sum/subtype types for the
owners, seam samples and probes. Here we transport all of these
records through finite numberings and show their encoded record
occurs in the serial list. No metric values are encoded or guessed.
The code-compilation and geometric success implications are separate.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search

variable {V E X : Type} [Fintype V] [Fintype E] [Fintype X]

/-- The two masks are transported exactly by the edge numbering. -/
def maskEquiv {A B : Type*} (i : A ≃ B) (s : Finset A) :
    ↥s ≃ ↥(s.map i.toEmbedding) where
  toFun x := ⟨i x, mem_map.mpr ⟨x, x.property, rfl⟩⟩
  invFun y := ⟨i.symm y, by simpa using y.property⟩
  left_inv x := Subtype.ext (i.symm_apply_apply x)
  right_inv y := Subtype.ext (i.apply_symm_apply y)

def outerEquiv {A B : Type*} (i : A ≃ B) (s : Finset A) :
    {x : A // x ∉ s} ≃ {x : B // x ∉ s.map i.toEmbedding} where
  toFun x := ⟨i x, by simpa using x.property⟩
  invFun y := ⟨i.symm y, by simpa using y.property⟩
  left_inv x := Subtype.ext (i.symm_apply_apply x)
  right_inv y := Subtype.ext (i.apply_symm_apply y)

/-- The shape data depend only on the finite drawing, masks and integer level. -/
def shapeOf (src dst : E → V) (S T : Finset E) {h i : ℕ}
    (hv : Fintype.card V ≤ h) (he : Fintype.card E ≤ h) (hi : i ≤ h) : Shape h :=
  let v := Fintype.equivFin V
  let e := Fintype.equivFin E
  ⟨⟨Fintype.card V,Nat.lt_succ_of_le hv⟩,⟨Fintype.card E,Nat.lt_succ_of_le he⟩,
    (v ∘ src ∘ e.symm,v ∘ dst ∘ e.symm,S.map e.toEmbedding,T.map e.toEmbedding,
      ⟨i,Nat.lt_succ_of_le hi⟩)⟩

namespace ShapeOf

variable (src dst : E → V) (S T : Finset E) {h i : ℕ}
    (hv : Fintype.card V ≤ h) (he : Fintype.card E ≤ h) (hi : i ≤ h)

abbrev shape := shapeOf src dst S T hv he hi
abbrev Nodes := (V ⊕ ↥T) ⊕ ({e : E // e ∉ S} × Bool)
abbrev Seams := {e : E // e ∉ S} × Fin 3

/-- This yields the original incidence diagram, with no omission of loops or
parallel edges, after the two changes of labels. -/
theorem incidence :
    ∀ e : E, (shape src dst S T hv he hi).2.2.1 (Fintype.equivFin E e) =
      Fintype.equivFin V (src e) ∧
      (shape src dst S T hv he hi).2.2.2.1 (Fintype.equivFin E e) =
        Fintype.equivFin V (dst e) := by
  intro e
  simp [shape,shapeOf,Function.comp_apply]

/-- The mask tests on numbered edges give exactly the geometric mask tests. -/
theorem masks (e : E) :
    ((Fintype.equivFin E e) ∈ (shape src dst S T hv he hi).short ↔ e ∈ S) ∧
    ((Fintype.equivFin E e) ∈ (shape src dst S T hv he hi).deleted ↔ e ∈ T) := by
  have hh (A : Finset E) : Fintype.equivFin E e ∈ A.map (Fintype.equivFin E).toEmbedding ↔ e ∈ A := by
    constructor
    · intro he'
      obtain ⟨f,hf,heq⟩ := Finset.mem_map.mp he'
      have eq : f = e := (Fintype.equivFin E).injective heq
      exact eq ▸ hf
    · intro he'
      exact Finset.mem_map.mpr ⟨e,he',rfl⟩
  exact ⟨hh S, hh T⟩

/-- The node labels match the private-owner type, including the two
inserted posts per long edge. -/
def nodeNames : Nodes (V := V) S T ≃ (shape src dst S T hv he hi).Nodes :=
  Equiv.sumCongr (Equiv.sumCongr (Fintype.equivFin V) (maskEquiv (Fintype.equivFin E) T))
    (Equiv.prodCongr (outerEquiv (Fintype.equivFin E) S) (Equiv.refl Bool))

def seamNames : Seams S ≃ (shape src dst S T hv he hi).Seams :=
  Equiv.prodCongr (outerEquiv (Fintype.equivFin E) S) (Equiv.refl (Fin 3))

/-- The source maps are stored exactly, not as witness approximations. -/
def clues (owner : Nodes (V := V) S T → X) (sample probe : Seams S → X) :
    (shape src dst S T hv he hi).Clues X :=
  (owner ∘ (nodeNames src dst S T hv he hi).symm,
   sample ∘ (seamNames src dst S T hv he hi).symm,
   probe ∘ (seamNames src dst S T hv he hi).symm)

omit [Fintype X] in
theorem clues_exact (owner : Nodes (V := V) S T → X) (sample probe : Seams S → X) :
    (∀ a, (clues src dst S T hv he hi owner sample probe).1 (nodeNames src dst S T hv he hi a) = owner a) ∧
    (∀ a, (clues src dst S T hv he hi owner sample probe).2.1 (seamNames src dst S T hv he hi a) = sample a) ∧
    (∀ a, (clues src dst S T hv he hi owner sample probe).2.2 (seamNames src dst S T hv he hi a) = probe a) := by
  simp [clues,Function.comp_apply]

/-- The exact record belongs to the actual emitted finite list of guesses. -/
def encode (n : ℕ) (hn : n ≤ 4 * Fintype.card X)
    (owner : Nodes (V := V) S T → X) (sample probe : Seams S → X) : Guess h X :=
  (⟨n,Nat.lt_succ_of_le hn⟩,⟨shape src dst S T hv he hi,clues src dst S T hv he hi owner sample probe⟩)

theorem encode_serial (n : ℕ) (hn : n ≤ 4 * Fintype.card X)
    (owner : Nodes (V := V) S T → X) (sample probe : Seams S → X)
    (stock : Stock h) (x : X) (l : List X) (hl : ∀ y, y ∈ l) :
    encode src dst S T hv he hi n hn owner sample probe ∈ stock.serial x l :=
  stock.complete x l hl _

end ShapeOf

#print axioms maskEquiv
#print axioms outerEquiv
#print axioms ShapeOf.incidence
#print axioms ShapeOf.masks
#print axioms ShapeOf.clues_exact
#print axioms ShapeOf.encode_serial
end KiwiLean.R412.Routing.Diagram.Search
