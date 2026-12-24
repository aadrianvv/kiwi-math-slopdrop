import KiwiLean.R418.SetOrbitDecorationEmbedding

/-! Untwisting a hereditary invariant subfamily of ordinary finite sets. Unrestricted
palettes can be infinite even at cardinality one (infinitely many heavy tag species).
The Burnside action must be restricted to *actual admissible* local types, before
counting, not truncated using an arbitrary inequivariant labelling. -/
namespace KiwiLean.R418
open Finset MulAction
variable {α β ι Γ : Type*} [Group Γ]

structure AdmissibleSets (G : Subgroup (Equiv.Perm α)) (π : α→β) where
  ok : Finset α→Prop
  translate : ∀ (g : G) s, ok s → ok (s.map g.val.toEmbedding)
  localize : ∀ s, ok s → ∀c, ok (OccupiedSetPattern.piece π s c)

namespace AdmissibleSets
variable {G : Subgroup (Equiv.Perm α)} {π : α→β} (P : AdmissibleSets G π)

/-- A type occurs if at least one of its real representatives is allowed. -/
def realised (C : Set α) (m : ℕ) (q : ExteriorSetPalette G C m) : Prop :=
  ∃s : LocalSets C m, Quotient.mk _ s=q ∧ P.ok s.val.val

abbrev Palette (C : Set α) (m : ℕ) := {q : ExteriorSetPalette G C m // P.realised C m q}

/-- The cocycle action restricts on the genuine admissible fibres, even when the
original unrestricted fibres are infinite. -/
def transport (h : Γ→*G) (ρ : Γ→*Equiv.Perm ι) (C : ι→Set α) (m : ι→ℕ)
    (hc : ∀g i,(h g).val '' C i=C (ρ g i)) (hm : ∀g i,m (ρ g i)=m i) :
    PaletteTransport ρ (fun i=>P.Palette (C i) (m i)) where
  push g i j eq x := ⟨(actualPaletteTransport h ρ C m hc hm).push g i j eq x.val,by
    obtain ⟨s,e,ok⟩ := x.property
    rw [←e]
    let t : LocalSets (C j) (m j) := ⟨⟨s.val.val.map (h g).val.toEmbedding,
      (card_map _).trans (s.val.property.trans ((hm g i).symm.trans (congrArg m eq)))⟩,by
      intro z hz
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
      exact ((hc g i).trans (congrArg C eq)) ▸ Set.mem_image_of_mem (h g).val (s.property a ha)⟩
    exact ⟨t,rfl,P.translate (h g) _ ok⟩⟩
  unit i e x := Subtype.ext ((actualPaletteTransport h ρ C m hc hm).unit i e x.val)
  comp g k i j l ij jl il x := Subtype.ext ((actualPaletteTransport h ρ C m hc hm).comp g k i j l ij jl il x.val)

open OccupiedSetPattern

def twistsAt (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (r : DecorationGraph β ℕ) := P.transport (stabilizerOf ρ r).subtype (sites ρ r) (C π) m
      (fun g i=>cell_image π ρ commute g.val i.val.1) (fun _ _=>rfl)

noncomputable def coloursAt {r : DecorationGraph β ℕ} (s : Finset α) (rfls : shape π s=r) (ok : P.ok s) :
    (i : r.graph)→P.Palette (C π i) (m i) := fun i=>
  ⟨colours G π s rfls i,⟨raw π s rfls i,rfl,P.localize s ok i.val.1⟩⟩

theorem coloursAt_translate (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    {r : DecorationGraph β ℕ} (g : stabilizerOf ρ r) (s : Finset α) (hs : shape π s=r) (ok : P.ok s) :
    (P.twistsAt ρ commute r).translate g (P.coloursAt s hs ok)=
      P.coloursAt (s.map g.val.val.toEmbedding) (fixes_shape π ρ commute g hs) (P.translate g.val _ ok) := by
  funext j
  apply Subtype.ext
  exact congrFun (colours_translate π ρ commute g s hs) j

/-- Abstract arbitrary-group Burnside comparison for an equivariant palette family.
Only each admissible fibre, rather than its ambient unrestricted palette, is finite. -/
noncomputable def untwist {γ : Type*} [Group γ] {ν : Type*} [Finite ν] (ρ : γ→*Equiv.Perm ν)
    {L : ν→Type*} (F : PaletteTransport ρ L) (c : ν→ℕ) (hc : ∀g i,c (ρ g i)=c i)
    (emb : ∀i,L i↪Fin (c i)) :
    letI := F.action; letI := (ordinaryPaletteTransport ρ c hc).action
    orbitRel.Quotient γ (∀i,L i) ↪ orbitRel.Quotient γ (∀i,Fin (c i)) := by
  classical
  let O := ordinaryPaletteTransport ρ c hc
  letI := F.action
  letI := O.action
  letI (i : ν) : Finite (L i) := Finite.of_injective (emb i) (emb i).injective
  let X := orbitRel.Quotient γ (∀i,L i)
  let Y := orbitRel.Quotient γ (∀i,Fin (c i))
  have cmp : Nat.card X≤Nat.card Y := by
    apply twisted_orbit_count_le_arbitrary_group ρ _ _ emb hc
    · intro g i; exact ⟨F.push g i (ρ g i) rfl,fun x=>F.translate_at g x i (ρ g i) rfl⟩
    · intro g x i; exact congrArg Fin.val (O.translate_at g x i (ρ g i) rfl)
  letI : Fintype X := Fintype.ofFinite _
  letI : Fintype Y := Fintype.ofFinite _
  exact ((Fintype.equivFin X).toEmbedding.trans (Fin.castLEEmb
    (by simpa only [Nat.card_eq_fintype_card] using cmp))).trans (Fintype.equivFin Y).symm.toEmbedding

end AdmissibleSets
#print axioms AdmissibleSets.coloursAt_translate
#print axioms AdmissibleSets.untwist
end KiwiLean.R418
