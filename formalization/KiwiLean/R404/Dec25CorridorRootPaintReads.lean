import KiwiLean.R404.Dec25CorridorPrunedPaintOracle

/-! No paint-to-old-bank observation occurs in the physical panel.
Besides the single original bank pair, every queried pair ends on a
paint shoulder at which the other bank has no direct contact. Combined
with disjoint paint squares, this rules out residual one-site grazing
tests without assigning them a limit by fiat. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RimRead
open Set GPSPlane.Cutoff.Moment
open scoped Classical

def rootQuery {ι:Type*}(inc:(Bool⊕ι)→ι→Prop)(j k:Bool⊕ι):Prop:=
  physicalQuery Sum.inr inc j k ∧ ((j=Sum.inl false ∧ k=Sum.inl true) ∨ ∃i,k=Sum.inr i)

private theorem only_sink {ι:Type*}(inc:(Bool⊕ι)→ι→Prop)(V W:(Bool⊕ι)→(Bool⊕ι)→Prop)
    (match':∀j k,(j=.inl false ∧ k=.inl true) ∨ (∃i,k=.inr i) → (V j k ↔ W j k))
    (l:List ι){j k:Bool⊕ι}(q:(j=.inl false ∧ k=.inl true) ∨ ∃i,k=.inr i):
    oracle Sum.inr inc V l j k ↔ oracle Sum.inr inc W l j k:=by
  induction l generalizing j k with
  | nil=>exact match' j k q
  | cons i l ih=>
    exact or_congr (ih q)
      (and_congr (or_congr Iff.rfl (ih (.inr ⟨i,rfl⟩))) (or_congr Iff.rfl (ih (.inr ⟨i,rfl⟩))))

theorem root_pruned_oracle {ι:Type*}(C:ι→Set Site)(P Q W:Set Site)
    (con:∀i,∀x∈C i,∀y∈C i,Walk (C i) x y)(l:List ι)(unique:l.Nodup):
    let B:=paintBank C P Q
    let inc:=fun j i=>(B j∩ C i).Nonempty
    across (filled C W l) P Q ↔ oracle Sum.inr inc
        (fun j k=>rootQuery inc j k ∧ across W (B j) (B k)) l (.inl false) (.inl true):=by
  dsimp only
  apply (pruned_oracle_exact C P Q W con l unique).trans
  apply only_sink
  · intro j k hit
    exact ⟨fun q=>⟨⟨q.1,hit⟩,q.2⟩,fun q=>⟨q.1.1,q.2⟩⟩
  exact Or.inl ⟨rfl,rfl⟩

theorem same_configuration_paint_reads {A:Finset Site}{r s t:ℕ}{c:Site}(mem:c∈A)(rs:r≤s)
    (apart:∀i j:A,i≠j→(r+s)<latticeDist i.val j.val)(P Q:Set Site)(σ:A→Bool)(b:Bool)(u:Config):
    let D:=boxAround c t \ boxAround c s
    let C:=clippedPieces A r D
    let W:=paintExteriorColor A r u b D
    let B:=paintBank C P Q
    let inc:=fun j i=>(B j∩C i).Nonempty
    across {x|x∈D ∧ fixedCoat A r σ u x=b} P Q ↔
      oracle Sum.inr inc (fun j k=>rootQuery inc j k ∧ across W (B j) (B k)) (enabledPaint σ b) (.inl false) (.inl true):=by
  intro D C W B inc
  have far:∀i j:A,i≠j→2*r<latticeDist i.val j.val:=by
    intro i j ij
    have d:=apart i j ij
    omega
  rw [paint_domain_filled σ u b D far]
  apply root_pruned_oracle _ _ _ _ (fun i _ hx _ hy=>annular_pieces_connected mem rs apart i hx hy)
  exact (Finset.nodup_toList _).filter _

#print axioms root_pruned_oracle
#print axioms same_configuration_paint_reads
end KiwiLean.R404.Triangular.RimRead
end
