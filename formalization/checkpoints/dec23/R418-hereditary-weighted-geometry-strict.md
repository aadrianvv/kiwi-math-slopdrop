# R418: intrinsic admissible weighted orbit geometry (strict)

A positive-weight colour graph is equivariantly inflated to an ordinary set with exactly its total weight, by enforcing indivisible coloured packets. Only admissible finite local type palettes enter Burnside. All original admissible finite-set orbits across all cardinalities inject simultaneously and weight-preservingly into real ordinary decoration orbits on the quotient. These are parts of the hereditary omega-partition argument, not yet a full group classification or Cameron completion badge.

UTF-8 restore paths under `formalization/`, with one trailing newline per source. Witnessed strict Lean 4.35.0 replay; sources, emitted objects, receipts are paired by digest.

```json
{
  "flags": [
    "-j1",
    "-DwarningAsError=true",
    "--error=hasSorry"
  ],
  "results": [
    {
      "module": "AdmissibleSetPalettes",
      "source_sha256": "80ce0ca8891bed0a8537ca27456cdc1137c8c8c5e68db6dd88b8aa076edd1181",
      "object_sha256": "6e9a5c2dd7ed80abae6fbc0f64758be4b296d6863015f2b5e27187f1af5137f1",
      "strict_log": "START=2026-12-23T02:48:23Z\n80ce0ca8891bed0a8537ca27456cdc1137c8c8c5e68db6dd88b8aa076edd1181  KiwiLean/R418/AdmissibleSetPalettes.lean\n'KiwiLean.R418.AdmissibleSets.coloursAt_translate' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.AdmissibleSets.untwist' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:48:29Z\n80ce0ca8891bed0a8537ca27456cdc1137c8c8c5e68db6dd88b8aa076edd1181  KiwiLean/R418/AdmissibleSetPalettes.lean\n6e9a5c2dd7ed80abae6fbc0f64758be4b296d6863015f2b5e27187f1af5137f1  .lake/build/lib/lean/KiwiLean/R418/AdmissibleSetPalettes.olean\n"
    },
    {
      "module": "AdmissibleSetEmbedding",
      "source_sha256": "8a461ec7d441f1b0280b3111bae85e4bb397ffceccc10f962c10b60aa393d020",
      "object_sha256": "22bd596735019e32124e93a94a3e633c78d36282a25ff85e1218a7a1a32965e9",
      "strict_log": "START=2026-12-23T02:50:02Z\n8a461ec7d441f1b0280b3111bae85e4bb397ffceccc10f962c10b60aa393d020  KiwiLean/R418/AdmissibleSetEmbedding.lean\n'KiwiLean.R418.AdmissibleSets.actual_embedding' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:50:16Z\n8a461ec7d441f1b0280b3111bae85e4bb397ffceccc10f962c10b60aa393d020  KiwiLean/R418/AdmissibleSetEmbedding.lean\n22bd596735019e32124e93a94a3e633c78d36282a25ff85e1218a7a1a32965e9  .lake/build/lib/lean/KiwiLean/R418/AdmissibleSetEmbedding.olean\n"
    },
    {
      "module": "WeightedGraphInflation",
      "source_sha256": "d8711a0be82ca46b77aa568e91e770b9d4a59cdb745a1e0752af40934653218d",
      "object_sha256": "ebd74836f6b7329c774889a26ee799efdb7a69ff7a791c09f6b16d26f46c2dba",
      "strict_log": "START=2026-12-23T02:53:43Z\nd8711a0be82ca46b77aa568e91e770b9d4a59cdb745a1e0752af40934653218d  KiwiLean/R418/WeightedGraphInflation.lean\n'KiwiLean.R418.WeightedGraphInflation.card_inflate' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.WeightedGraphInflation.family' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:53:47Z\nd8711a0be82ca46b77aa568e91e770b9d4a59cdb745a1e0752af40934653218d  KiwiLean/R418/WeightedGraphInflation.lean\nebd74836f6b7329c774889a26ee799efdb7a69ff7a791c09f6b16d26f46c2dba  .lake/build/lib/lean/KiwiLean/R418/WeightedGraphInflation.olean\n"
    }
  ]
}
```

## `KiwiLean/R418/AdmissibleSetPalettes.lean`

```lean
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
```

## `KiwiLean/R418/AdmissibleSetEmbedding.lean`

```lean
import KiwiLean.R418.AdmissibleSetPalettes

/-! Simultaneous weight-preserving embedding for the actual admissible orbit family.
Only the occupied admissible fibres need finite local budgets. -/
namespace KiwiLean.R418.AdmissibleSets
open Finset MulAction OccupiedSetPattern
variable {α β : Type*} [DecidableEq α] {G : Subgroup (Equiv.Perm α)} {π : α→β} (P : AdmissibleSets G π)

private noncomputable def plainData (x : (n : ℕ)×SetOrbits G α n) := x.2.out.val
abbrev X := {x : (n : ℕ)×SetOrbits G α n // P.ok (plainData x)}
private noncomputable def data (x : X P) := plainData x.val
private abbrev B (ρ : G→*Equiv.Perm β) := DecorationGraph.Orbits ρ.range ℕ
private noncomputable def base (ρ : G→*Equiv.Perm β) (x : X P) : B ρ := Quotient.mk _ (shape π (data P x))

private theorem plain_eq {x y : ((n : ℕ) × SetOrbits G α n)} (g : G) (eq : (plainData (G:=G) y).map g.val.toEmbedding=plainData (G:=G) x) : x=y := by
  obtain ⟨n,a⟩ := x
  obtain ⟨l,b⟩ := y
  have n_eq : l=n := by
    calc l = (plainData (G:=G) ⟨l,b⟩).card := b.out.property.symm
         _ = ((plainData (G:=G) ⟨l,b⟩).map g.val.toEmbedding).card := (Finset.card_map _).symm
         _ = (plainData (G:=G) ⟨n,a⟩).card := congrArg Finset.card eq
         _ = n := a.out.property
  subst l
  change b.out.val.map g.val.toEmbedding=a.out.val at eq
  apply congrArg (Sigma.mk n)
  calc a = Quotient.mk _ a.out := a.out_eq.symm
       _ = Quotient.mk _ b.out := by
         apply Quotient.sound
         refine ⟨g,Subtype.ext ?_⟩
         ext z
         rw [Set.powersetCard.coe_smul,Finset.mem_smul_finset,←eq,Finset.mem_map]
         rfl
       _ = b := b.out_eq

private noncomputable def align (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (q : B ρ) (x : {o : X P //base P ρ o=q}) :
    {g : G // shape π ((data P x.val).map g.val.toEmbedding)=q.out} := by
  have eq : Quotient.mk (orbitRel ρ.range (DecorationGraph β ℕ)) q.out=Quotient.mk _ (shape π (data P x.val)) :=
    q.out_eq.trans x.property.symm
  apply Classical.choice
  obtain ⟨g,hg⟩ := Quotient.exact eq
  obtain ⟨h,hh⟩ := g.property
  exact ⟨⟨h,by rw [←shape_translate π ρ commute,hh];exact hg⟩⟩

private abbrev Twisted (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x)) (r : DecorationGraph β ℕ) :=
  @Quotient _ (@orbitRel (stabilizerOf ρ r) ((i : r.graph)→P.Palette (C π i) (m i)) _ (P.twistsAt ρ commute r).action)
private abbrev Untwisted (ρ : G→*Equiv.Perm β) (K : ℕ→ℕ) (r : DecorationGraph β ℕ) :=
  @Quotient _ (@orbitRel (stabilizerOf ρ r) ((i : r.graph)→Fin (K (m i))) _ (ordinary ρ K r).action)

private noncomputable def injectedFibre (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (q : B ρ) : {x : X P //base P ρ x=q} ↪ Twisted P ρ commute q.out := by
  classical
  letI := (P.twistsAt ρ commute q.out).action
  let a := align P ρ commute q
  let U (x : {o : X P //base P ρ o=q}) := (data P x.val).map (a x).val.val.toEmbedding
  have ok (x) : P.ok (U x) := P.translate (a x).val _ x.val.property
  let code (x : {o : X P //base P ρ o=q}) : Twisted P ρ commute q.out := Quotient.mk _ (P.coloursAt (U x) (a x).property (ok x))
  refine ⟨code,?_⟩
  intro x y he
  obtain ⟨g,hg⟩ := Quotient.exact he
  have cm := (P.coloursAt_translate ρ commute g (U y) (a y).property (ok y)).symm.trans hg
  obtain ⟨k,hk⟩ := match_colours π _ _ _ _ (funext (fun i=>congrArg Subtype.val (congrFun cm i)))
  let f : G := (a x).val⁻¹*k*g.val*(a y).val
  apply Subtype.ext
  apply Subtype.ext
  apply plain_eq f
  have step := congrArg (fun s : Finset α=>s.map (a x).val.val.symm.toEmbedding) hk
  change (((((data P y.val).map (a y).val.val.toEmbedding).map g.val.val.toEmbedding).map k.val.toEmbedding).map (a x).val.val.symm.toEmbedding)=
    (((data P x.val).map (a x).val.val.toEmbedding).map (a x).val.val.symm.toEmbedding) at step
  simp only [Finset.map_map] at step
  have back : (a x).val.val.toEmbedding.trans (a x).val.val.symm.toEmbedding=Function.Embedding.refl α :=
    Function.Embedding.ext (fun v=>(a x).val.val.symm_apply_apply v)
  rw [back,Finset.map_refl] at step
  exact step

private noncomputable def joinPaint (ρ : G→*Equiv.Perm β) (K : ℕ→ℕ) :
    ((q : B ρ)× Untwisted ρ K q.out) ↪ DecorationGraph.Orbits (finiteAgreementClosure ρ.range) (Tag K) := by
  let code (p : (q : B ρ)× Untwisted ρ K q.out) : DecorationGraph.Orbits (finiteAgreementClosure ρ.range) (Tag K) :=
    Quotient.mk _ (paint p.1.out p.2.out)
  refine ⟨code,?_⟩
  rintro ⟨q,a⟩ ⟨p,b⟩ he
  obtain ⟨f,hf⟩ := Quotient.exact he
  obtain ⟨g,hg⟩ := paint_lift ρ b.out a.out f.property hf
  have key : q=p := by
    calc q = Quotient.mk _ q.out := q.out_eq.symm
         _ = Quotient.mk _ p.out := Quotient.sound ⟨ρ.rangeRestrict g,paint_shape_move b.out a.out _ hg⟩
         _ = p := p.out_eq
  subst p
  apply congrArg (Sigma.mk q)
  obtain ⟨h,hh⟩ := same_paint ρ q.out K b.out a.out hg
  let := (ordinary ρ K q.out).action
  calc a = Quotient.mk _ a.out := a.out_eq.symm
       _ = Quotient.mk _ b.out := Quotient.sound ⟨h,hh⟩
       _ = b := b.out_eq

/-- Actual admissible n-set orbits across all n embed weight-preservingly into
the closure's ordinary decoration orbits. This version applies to weighted graph inflations. -/
theorem actual_embedding (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (K : ℕ→ℕ) (emb : ∀c j,P.Palette (cells π c) j↪Fin (K j)) :
    ∃E : X P ↪ DecorationGraph.Orbits (finiteAgreementClosure ρ.range) (Tag K),
      ∀x,DecorationGraph.orbitWt (finiteAgreementClosure ρ.range) (fun t : Tag K=>t.1+1) (E x)=x.val.1 := by
  classical
  let F (q : B ρ) : {x : X P //base P ρ x=q} ↪ Untwisted ρ K q.out :=
    (injectedFibre P ρ commute q).trans (untwist (sites ρ q.out) (P.twistsAt ρ commute q.out)
      (fun i=>K (m i)) (fun _ _=>rfl) (fun i=>emb i.val.1 (m i)))
  let code := (Equiv.sigmaFiberEquiv (base P ρ)).symm.toEmbedding.trans
    ((Function.Embedding.refl (B ρ)).sigmaMap (β':=fun q : B ρ=>Untwisted ρ K q.out) F)
  refine ⟨code.trans (joinPaint ρ K),?_⟩
  intro x
  change (paint (code x).1.out (code x).2.out).wt (fun t=>t.1+1)=x.val.1
  rw [paint_wt,DecorationGraph.wt_out]
  exact (shape_weight π (data P x)).trans x.val.2.out.property

#print axioms actual_embedding
end KiwiLean.R418.AdmissibleSets
```

## `KiwiLean/R418/WeightedGraphInflation.lean`

```lean
import KiwiLean.R418.AdmissibleSetPalettes

/-! A colour of weight w contributes an indivisible packet of precisely w physical
sites. Equivariant inflation implements the weight as ordinary cardinality without
allowing fragments of unused high-weight colours into the size-one palette. -/
namespace KiwiLean.R418.WeightedGraphInflation
open Finset MulAction
variable {α β T : Type*}

abbrev Slot (w : T→ℕ) := Option ((t : T)×Fin (w t))
abbrev Space (α : Type*) (w : T→ℕ) := α×Slot w

private def child (w : T→ℕ) (p : α×T) : Fin (w p.2) ↪ Space α w :=
  ⟨fun i=>(p.1,some ⟨p.2,i⟩),fun _ _ h=>sigma_mk_injective (β:=fun t:T=>Fin (w t)) (i:=p.2) (Option.some.inj (congrArg Prod.snd h))⟩

noncomputable def inflate (w : T→ℕ) (a : DecorationGraph α T) : Finset (Space α w) := by
  classical exact a.graph.biUnion (fun p=>univ.map (child w p))

@[simp] theorem mem_inflate (w : T→ℕ) (a : DecorationGraph α T) (x : α) (t : T) (i : Fin (w t)) :
    (x, some ⟨t,i⟩)∈inflate w a ↔ (x,t)∈a.graph := by
  classical
  constructor
  · intro h
    obtain ⟨p,hp,hz⟩ := mem_biUnion.mp h
    obtain ⟨j,_,e⟩ := mem_map.mp hz
    have ex : p.1=x := congrArg Prod.fst e
    have et : p.2=t := congrArg Sigma.fst (Option.some.inj (congrArg Prod.snd e))
    have eqp : p=(x,t) := Prod.ext ex et
    exact eqp ▸ hp
  · intro h
    exact mem_biUnion.mpr ⟨(x,t),h,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩

@[simp] theorem no_dummy (w : T→ℕ) (a : DecorationGraph α T) (x : α) : (x,none)∉inflate w a := by
  classical
  intro h; obtain ⟨p,_,hz⟩ := mem_biUnion.mp h; obtain ⟨j,_,e⟩ := mem_map.mp hz
  exact Option.some_ne_none _ (congrArg Prod.snd e)

theorem card_inflate (w : T→ℕ) (a : DecorationGraph α T) : (inflate w a).card=a.wt w := by
  classical
  unfold inflate DecorationGraph.wt
  rw [card_biUnion]
  · simp
  · intro p _ q _ ne
    apply disjoint_left.mpr
    intro x h h'
    obtain ⟨i,_,e⟩ := mem_map.mp h; obtain ⟨j,_,f⟩ := mem_map.mp h'
    have he := e.trans f.symm
    have ex : p.1=q.1 := congrArg (Prod.fst : Space α w→α) he
    have et : p.2=q.2 := congrArg Sigma.fst (Option.some.inj (congrArg (Prod.snd : Space α w→Slot w) he))
    exact ne (Prod.ext ex et)

theorem injective (w : T→ℕ) (positive : ∀t,0<w t) : Function.Injective (inflate (α:=α) w) := by
  intro a b he
  apply DecorationGraph.ext
  ext ⟨x,t⟩
  exact (mem_inflate w a x t ⟨0,positive t⟩).symm.trans (he ▸ mem_inflate w b x t ⟨0,positive t⟩)

def lifted (w : T→ℕ) : Equiv.Perm α →*Equiv.Perm (Space α w) where
  toFun g := g.prodCongr (Equiv.refl (Slot w))
  map_one' := Equiv.ext (fun _=>rfl)
  map_mul' _ _ := Equiv.ext (fun _=>rfl)

theorem lift_inj (w : T→ℕ) : Function.Injective (lifted (α:=α) w) := by
  intro f g he
  exact Equiv.ext (fun x=>congrArg (fun e : Equiv.Perm (Space α w)=>(e (x,none)).1) he)

abbrev Group (G : Subgroup (Equiv.Perm α)) (w : T→ℕ) := G.map (lifted w)

noncomputable def liftEquiv (G : Subgroup (Equiv.Perm α)) (w : T→ℕ) : G≃*Group G w :=
  MulEquiv.ofBijective ((lifted w).subgroupMap G) ⟨fun x y h=>Subtype.ext (lift_inj w (congrArg Subtype.val h)),
    fun g=>by obtain ⟨h,hh,eq⟩ := g.property; exact ⟨⟨h,hh⟩,Subtype.ext eq⟩⟩

theorem equivariant (w : T→ℕ) (g : Equiv.Perm α) (a : DecorationGraph α T) :
    (inflate w a).map ((lifted w g).toEmbedding)=inflate w (a.change g) := by
  ext ⟨x,j⟩
  obtain ⟨y,rfl⟩ := g.surjective x
  have mapped := Finset.mem_map' ((lifted w g).toEmbedding) (a:=(y,j)) (s:=inflate w a)
  change ((lifted w g).toEmbedding (y,j))∈_ ↔ _
  rw [mapped]
  cases j with
  | none => exact ⟨fun h=>(no_dummy w a y h).elim,fun h=>(no_dummy w (a.change g) (g y) h).elim⟩
  | some z => rcases z with ⟨t,i⟩; exact (mem_inflate _ _ _ _ _).trans ((DecorationGraph.mem_change g a y t).symm.trans (mem_inflate w (a.change g) (g y) t i).symm)

noncomputable def part (π : α→β) (a : DecorationGraph α T) (c : β) : DecorationGraph α T := by
  classical exact ⟨a.graph.filter (fun p=>π p.1=c)⟩

theorem localize (w : T→ℕ) (π : α→β) (a : DecorationGraph α T) (c:β) :
    OccupiedSetPattern.piece (fun p : Space α w=>π p.1) (inflate w a) c=inflate w (part π a c) := by
  classical
  ext ⟨x,j⟩
  rw [OccupiedSetPattern.mem_piece]
  cases j with
  | none => simp
  | some z => rcases z with ⟨t,i⟩; simp [part]

/-- The admissibility condition is literal equality to an inflation, not an external
growth requirement. It is invariant and survives taking any partition slice. -/
def family (G : Subgroup (Equiv.Perm α)) (w : T→ℕ) (π : α→β) :
    AdmissibleSets (Group G w) (fun p : Space α w=>π p.1) where
  ok s := ∃a : DecorationGraph α T,inflate w a=s
  translate g s hs := by
    obtain ⟨a,rfl⟩ := hs
    obtain ⟨h,_,eq⟩ := g.property
    exact ⟨a.change h,eq ▸ (equivariant w h a).symm⟩
  localize s hs c := by obtain ⟨a,rfl⟩ := hs; exact ⟨part π a c,(localize w π a c).symm⟩

#print axioms card_inflate
#print axioms family
end KiwiLean.R418.WeightedGraphInflation
```
