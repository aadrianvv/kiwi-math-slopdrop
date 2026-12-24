import KiwiLean.S0047.EnlargedColumnSector
import OAI.RepresentationTheory.Saxl.BandSupport

/-! Composition in the *cyclic* space of a literal product word. Neither
an ordinary block multiplicity nor a product-image containment is an input.
The recursive statement at the end allows arbitrary finite trees of
independently prescribed column cuts and disjoint local alphabets. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl Equiv Equiv.Perm Representation
open scoped TensorProduct Classical

def wordSupported {k d:ℕ} (a:Nat.Partition k) (v:WordSpace k d) : Prop :=
  ∃u : IntertwiningMap (spechtRep (partitionTableau a)) (cyclic (wordRep k d) v).toRepresentation, u≠0

def embedCyclic {k d:ℕ} (v:WordSpace k d) :
    IntertwiningMap (cyclic (wordRep k d) v).toRepresentation (wordRep k d) where
  toLinearMap := (cyclic (wordRep k d) v).toSubmodule.subtype
  isIntertwining' _ := rfl

lemma embedCyclic_comp_ne {k d:ℕ} {a:Nat.Partition k} (v:WordSpace k d)
    (u : IntertwiningMap (spechtRep (partitionTableau a)) (cyclic (wordRep k d) v).toRepresentation)
    (hu:u≠0) : (embedCyclic v).comp u≠0 := by
  intro eq; apply hu; apply IntertwiningMap.ext; apply LinearMap.ext; intro x
  apply Subtype.ext
  exact congrArg (fun (t : IntertwiningMap (spechtRep (partitionTableau a)) (wordRep k d)) => t x) eq

theorem column_cyclic {k r d:ℕ} (a:Nat.Partition k) (b:Nat.Partition r) (z:Nat.Partition (k+r))
    (L:List (ℕ×ℕ)) (A:YoungDiagram.ofPartition a=inn L)
    (B:YoungDiagram.ofPartition b=wt L) (Z:YoungDiagram.ofPartition z=out L)
    (u:WordSpace k d) (v:WordSpace r d) (q:Fin d→Bool)
    (left:u∈alphabetSub k d (fun i=>q i=true)) (right:v∈alphabetSub r d (fun i=>q i=false))
    (hu:wordSupported a u) (hv:wordSupported b v) :
    wordSupported z (positionProduct (splitEquiv k r) u v) :=by
  obtain ⟨f,nf⟩:=hu; obtain ⟨g,ng⟩:=hv
  apply column_sector a b z L A B Z ((embedCyclic u).comp f) ((embedCyclic v).comp g)
    (embedCyclic_comp_ne u f nf) (embedCyclic_comp_ne v g ng) q
  · intro x
    exact (alphabetSub_iff _ _).mp (cyclic_alphabet _ u left (f x).val (f x).property)
  · intro x
    exact (alphabetSub_iff _ _).mp (cyclic_alphabet _ v right (g x).val (g x).property)
  · intro x y
    exact product_mem_cyclic _ u v _ _ (f x).property (g y).property

/-- A proof tree of local spectra, recording actual word vectors at the
leaves. The joins contain no representation-theoretic premises. -/
inductive ColumnPacking (d:ℕ) : {n:ℕ} → Nat.Partition n → WordSpace n d → Prop where
  | leaf {n} (p:Nat.Partition n) (w:WordSpace n d) (h:wordSupported p w) : ColumnPacking d p w
  | join {k r} {a:Nat.Partition k} {b:Nat.Partition r} (z:Nat.Partition (k+r))
      {u:WordSpace k d} {v:WordSpace r d} (L:List (ℕ×ℕ))
      (A:YoungDiagram.ofPartition a=inn L) (B:YoungDiagram.ofPartition b=wt L)
      (Z:YoungDiagram.ofPartition z=out L) (q:Fin d→Bool)
      (left:u∈alphabetSub k d (fun i=>q i=true)) (right:v∈alphabetSub r d (fun i=>q i=false))
      (hu:ColumnPacking d a u) (hv:ColumnPacking d b v) :
      ColumnPacking d z (positionProduct (splitEquiv k r) u v)

theorem ColumnPacking.sound {n d:ℕ} {p:Nat.Partition n} {w:WordSpace n d}
    (h:ColumnPacking d p w) : wordSupported p w := by
  induction h with
  | leaf p w hw => exact hw
  | join z L A B Z q l r _ _ hl hr => exact column_cyclic _ _ z L A B Z _ _ q l r hl hr

#print axioms column_cyclic
#print axioms ColumnPacking.sound
end
end KiwiLean.S0047.ColumnLR
