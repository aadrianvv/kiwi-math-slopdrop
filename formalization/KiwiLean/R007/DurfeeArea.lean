import KiwiLean.R007.DurfeeAssembly
/-! The three blocks of the actual glued diagram are disjoint, hence its
true cardinality is square area plus both independent wing areas. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open YoungDiagram Finset
theorem glue_card (d:ℕ) (r l:Thin d):(glue d r l).card=d^2+r.val.card+l.val.card := by
  let sq:=Finset.range d ×ˢ Finset.range d
  let R (z:ℕ×ℕ):ℕ×ℕ := (z.1,d+z.2)
  let L (z:ℕ×ℕ):ℕ×ℕ := (d+z.2,z.1)
  have iR:Function.Injective R:=by
    rintro ⟨a,b⟩ ⟨c,e⟩ eq
    change (a,d+b)=(c,d+e) at eq
    simpa using eq
  have iL:Function.Injective L:=by
    rintro ⟨a,b⟩ ⟨c,e⟩ eq
    change (d+b,a)=(d+e,c) at eq
    have r: a=c:=congrArg Prod.snd eq
    have s: d+b=d+e:=congrArg Prod.fst eq
    exact Prod.ext r (Nat.add_left_cancel s)
  have dR:Disjoint sq (r.val.cells.image R):=by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ hs hr
    have low: j<d:=Finset.mem_range.mp (Finset.mem_product.mp hs).2
    obtain ⟨⟨u,v⟩,_,eq⟩:=Finset.mem_image.mp hr
    have high:d+v=j:=congrArg Prod.snd eq
    omega
  have dL:Disjoint (sq ∪ r.val.cells.image R) (l.val.cells.image L):=by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ hs hl
    obtain ⟨⟨u,v⟩,_,eq⟩:=Finset.mem_image.mp hl
    have high:d+v=i:=congrArg Prod.fst eq
    have low:i<d:=by
      rcases Finset.mem_union.mp hs with h|h
      · exact Finset.mem_range.mp (Finset.mem_product.mp h).1
      · obtain ⟨⟨x,y⟩,xy,e⟩:=Finset.mem_image.mp h
        have ix:x=i:=congrArg Prod.fst e
        exact ix ▸ r.property x y xy
    omega
  change (glue d r l).cells.card=_
  rw [glue_as_union]
  change ((sq∪r.val.cells.image R)∪l.val.cells.image L).card=_
  rw [Finset.card_union_of_disjoint dL,Finset.card_union_of_disjoint dR,
    Finset.card_image_of_injective _ iR,Finset.card_image_of_injective _ iL]
  simp [sq,pow_two]
#print axioms glue_card
end KiwiLean.R007
