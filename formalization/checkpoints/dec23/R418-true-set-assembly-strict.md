# R418: strict true finite-set orbit assembly

For any actual subgroup and equivariant partition, all original n-set orbits simultaneously inject, weight-preservingly, into ordinary decorated orbits of the actual closed quotient, given only intrinsic finite-exterior colour bounds. The stabilizer twist is intrinsic and no equivariant colouring is assumed. The resulting original set-orbit generating series is summable whenever the quotient is hereditarily cellular and the local positive-weight palette majorant converges. The final arbitrary Cameron limit and the deduction of these local bounds on genuine components are not asserted in this checkpoint.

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
      "module": "IntrinsicPaletteActions",
      "source_sha256": "ad081ac74849f30582ac8c5bceb2716b676e5b1e6e481b8bd8aeb38de5face43",
      "object_sha256": "cb2847f1d0835d50c4aba31a062057c381178a2ef3fa7213792fe6974aae8092",
      "strict_log": "START=2026-12-23T02:15:10Z\nad081ac74849f30582ac8c5bceb2716b676e5b1e6e481b8bd8aeb38de5face43  KiwiLean/R418/IntrinsicPaletteActions.lean\n'KiwiLean.R418.actual_stabilizer_palette_embedding' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:15:13Z\nad081ac74849f30582ac8c5bceb2716b676e5b1e6e481b8bd8aeb38de5face43  KiwiLean/R418/IntrinsicPaletteActions.lean\ncb2847f1d0835d50c4aba31a062057c381178a2ef3fa7213792fe6974aae8092  .lake/build/lib/lean/KiwiLean/R418/IntrinsicPaletteActions.olean\n"
    },
    {
      "module": "PointwisePermutationClosure",
      "source_sha256": "38e10522c7483090f944cfb6814cfd973d0f302e6fe98af8b2d7fb23321fb176",
      "object_sha256": "3ea0a9d6b8fecaa21fb66ecaf2a2bd37976380e84cb261b7ee8ae26200844789",
      "strict_log": "START=2026-12-23T02:15:35Z\n38e10522c7483090f944cfb6814cfd973d0f302e6fe98af8b2d7fb23321fb176  KiwiLean/R418/PointwisePermutationClosure.lean\n'KiwiLean.R418.finiteAgreementClosure_iff_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.match_finiteAgreementClosure_iff' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.finiteAgreement_count' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:15:39Z\n38e10522c7483090f944cfb6814cfd973d0f302e6fe98af8b2d7fb23321fb176  KiwiLean/R418/PointwisePermutationClosure.lean\n3ea0a9d6b8fecaa21fb66ecaf2a2bd37976380e84cb261b7ee8ae26200844789  .lake/build/lib/lean/KiwiLean/R418/PointwisePermutationClosure.olean\n"
    },
    {
      "module": "OccupiedSetPattern",
      "source_sha256": "cf67c4b826f1e105741a748044cf180878390cf7579250136bb9d04956da75a6",
      "object_sha256": "f48b4b57592560164473c37e2f4e54034f150b538da9bc82d8e12cd2c57da20e",
      "strict_log": "START=2026-12-23T02:16:02Z\ncf67c4b826f1e105741a748044cf180878390cf7579250136bb9d04956da75a6  KiwiLean/R418/OccupiedSetPattern.lean\n'KiwiLean.R418.OccupiedSetPattern.shape_translate' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.OccupiedSetPattern.shape_weight' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:16:06Z\ncf67c4b826f1e105741a748044cf180878390cf7579250136bb9d04956da75a6  KiwiLean/R418/OccupiedSetPattern.lean\nf48b4b57592560164473c37e2f4e54034f150b538da9bc82d8e12cd2c57da20e  .lake/build/lib/lean/KiwiLean/R418/OccupiedSetPattern.olean\n"
    },
    {
      "module": "TrueSetDecorations",
      "source_sha256": "d86ac40ec68f8c148c095b7a3207a0a353f49d5cda799c41c3f0d75385455073",
      "object_sha256": "61885d7ee4a46c2f1f285be2a9d4067f933e1bd6e8a76918017ae9690500af54",
      "strict_log": "START=2026-12-23T02:16:47Z\nd86ac40ec68f8c148c095b7a3207a0a353f49d5cda799c41c3f0d75385455073  KiwiLean/R418/TrueSetDecorations.lean\n'KiwiLean.R418.OccupiedSetPattern.match_colours' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.OccupiedSetPattern.paint_lift' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:16:50Z\nd86ac40ec68f8c148c095b7a3207a0a353f49d5cda799c41c3f0d75385455073  KiwiLean/R418/TrueSetDecorations.lean\n61885d7ee4a46c2f1f285be2a9d4067f933e1bd6e8a76918017ae9690500af54  .lake/build/lib/lean/KiwiLean/R418/TrueSetDecorations.olean\n"
    },
    {
      "module": "SetOrbitDecorationEmbedding",
      "source_sha256": "dc459ad24523922c444805c6f66229d3032f61ba980c14d753bb7715af57a2a1",
      "object_sha256": "6eb9403990c5a6eaf6e8771caf4dd87d9127d4d31bf08cc5ca0a4ca81c90d19f",
      "strict_log": "START=2026-12-23T02:18:35Z\ndc459ad24523922c444805c6f66229d3032f61ba980c14d753bb7715af57a2a1  KiwiLean/R418/SetOrbitDecorationEmbedding.lean\n'KiwiLean.R418.OccupiedSetPattern.setOrbit_decoration_embedding' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\nEXIT=0\nEND=2026-12-23T02:18:40Z\ndc459ad24523922c444805c6f66229d3032f61ba980c14d753bb7715af57a2a1  KiwiLean/R418/SetOrbitDecorationEmbedding.lean\n6eb9403990c5a6eaf6e8771caf4dd87d9127d4d31bf08cc5ca0a4ca81c90d19f  .lake/build/lib/lean/KiwiLean/R418/SetOrbitDecorationEmbedding.olean\n"
    },
    {
      "module": "UnlabelledAssemblyEndpoint",
      "source_sha256": "e5463dc332ac4dbb96d5791fd3bb8db4840edaffc2768d50bfccfd959118ef1a",
      "object_sha256": "5e351bd895901be89757457ca980c8e5c347188eb54cf424a97db61054f4fbd3",
      "strict_log": "START=2026-12-23T02:18:49Z\ne5463dc332ac4dbb96d5791fd3bb8db4840edaffc2768d50bfccfd959118ef1a  KiwiLean/R418/UnlabelledAssemblyEndpoint.lean\n'KiwiLean.R418.partition_set_series_of_cellular' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:18:53Z\ne5463dc332ac4dbb96d5791fd3bb8db4840edaffc2768d50bfccfd959118ef1a  KiwiLean/R418/UnlabelledAssemblyEndpoint.lean\n5e351bd895901be89757457ca980c8e5c347188eb54cf424a97db61054f4fbd3  .lake/build/lib/lean/KiwiLean/R418/UnlabelledAssemblyEndpoint.olean\n"
    }
  ]
}
```

## `KiwiLean/R418/IntrinsicPaletteActions.lean`

```lean
import KiwiLean.R418.ExteriorSetTransport
import KiwiLean.R418.InfiniteStabilizerBurnside

/-! The two actions in the twisting comparison, realized on one common
position stabilizer. Finite local palette numberings are used only to
bound fibre cardinalities and are never asserted to commute with it. -/
namespace KiwiLean.R418
open Equiv MulAction Finset
variable {ι Γ α : Type*} [Group Γ]

/-- Covariant transports along the genuine position action. The explicit
target and equality avoid reliance on a global trivialization of the
family, including when several positions carry different quotient types. -/
structure PaletteTransport (ρ : Γ→*Equiv.Perm ι) (P : ι→Type*) where
  push (g : Γ) (i j : ι) (eq : ρ g i=j) : P i→P j
  unit (i) (eq : ρ 1 i=i) (x) : push 1 i i eq x=x
  comp (g h : Γ) (i j k : ι) (ij : ρ h i=j) (jk : ρ g j=k) (ik : ρ (g*h) i=k) (x) :
    push (g*h) i k ik x=push g j k jk (push h i j ij x)

namespace PaletteTransport
variable {ρ : Γ→*Equiv.Perm ι} {P : ι→Type*} (F : PaletteTransport ρ P)

def translate (g : Γ) (x : ∀i,P i) (j : ι) : P j :=
  F.push g ((ρ g).symm j) j ((ρ g).apply_symm_apply j) (x ((ρ g).symm j))

theorem translate_at (g : Γ) (x : ∀i,P i) (i j : ι) (eq : ρ g i=j) :
    F.translate g x j=F.push g i j eq (x i) := by
  unfold translate
  have inv : (ρ g).symm j=i := (ρ g).symm_apply_eq.mpr eq.symm
  subst i
  rfl

@[instance_reducible] def action : MulAction Γ (∀i,P i) where
  smul := F.translate
  one_smul x := funext (fun i=>by
    change F.translate 1 x i=x i
    have e : ρ 1 i=i := by simp
    rw [F.translate_at 1 x i i e,F.unit])
  mul_smul g h x := funext (fun k=>by
    change F.translate (g*h) x k=F.translate g (F.translate h x) k
    obtain ⟨i,ei⟩ := (ρ (g*h)).surjective k
    let j := ρ h i
    have ej : ρ g j=k := by simpa only [map_mul,Equiv.Perm.mul_apply,j] using ei
    rw [F.translate_at (g*h) x i k ei,F.translate_at g (F.translate h x) j k ej,
      F.translate_at h x i j rfl,F.comp g h i j k rfl ej ei])

end PaletteTransport

private def pushLocal {G : Subgroup (Equiv.Perm α)} (g : G) {C D : Set α} {n m : ℕ}
    (cells : g.val '' C=D) (sizes : n=m) (x : LocalSets C n) : LocalSets D m :=
  ⟨⟨x.val.val.map g.val.toEmbedding,(Finset.card_map _).trans (x.val.property.trans sizes)⟩,by
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hz
    exact cells ▸ Set.mem_image_of_mem g.val (x.property a ha)⟩

private def pushType {G : Subgroup (Equiv.Perm α)} (g : G) {C D : Set α} {n m : ℕ}
    (cells : g.val '' C=D) (sizes : n=m) : ExteriorSetPalette G C n → ExteriorSetPalette G D m :=
  Quotient.map (pushLocal g cells sizes) (fun _ _ h=>by
    subst D
    exact exteriorSet_translate g h)

/-- The named local-type fibres carry the genuinely transported action:
products and inverses follow from the literal action of the original
group on the underlying finite sets. -/
def actualPaletteTransport {G : Subgroup (Equiv.Perm α)} (h : Γ→*G) (ρ : Γ→*Perm ι)
    (C : ι→Set α) (m : ι→ℕ)
    (hc : ∀g i,(h g).val '' C i=C (ρ g i))
    (hm : ∀g i,m (ρ g i)=m i) :
    PaletteTransport ρ (fun i=>ExteriorSetPalette G (C i) (m i)) where
  push g i j eq := pushType (h g) ((hc g i).trans (congrArg C eq)) ((hm g i).symm.trans (congrArg m eq))
  unit i eq x := by
    induction x using Quotient.inductionOn with
    | _ s =>
      apply congrArg (Quotient.mk _)
      apply Subtype.ext
      apply Subtype.ext
      change s.val.val.map (h 1).val.toEmbedding=s.val.val
      rw [map_one]
      exact Finset.map_refl
  comp g k i j l ij jl il x := by
    induction x using Quotient.inductionOn with
    | _ s =>
      apply congrArg (Quotient.mk _)
      apply Subtype.ext
      apply Subtype.ext
      change s.val.val.map (h (g*k)).val.toEmbedding=(s.val.val.map (h k).val.toEmbedding).map (h g).val.toEmbedding
      rw [map_mul,Finset.map_map]
      rfl

def ordinaryPaletteTransport (ρ : Γ→*Perm ι) (c : ι→ℕ) (size : ∀g i,c (ρ g i)=c i) :
    PaletteTransport ρ (fun i=>Fin (c i)) where
  push g i _ eq x := x.cast ((size g i).symm.trans (congrArg c eq))
  unit _ _ _ := Fin.ext rfl
  comp _ _ _ _ _ _ _ _ _ := Fin.ext rfl

/-- An orbit injection for the full stabilizer of a concrete support
pattern, using genuine exterior transports and arbitrary nonequivariant
palette bounds. The two separate actions are pushed through the same
finite image by the infinite-group Burnside comparison. -/
noncomputable def actual_stabilizer_palette_embedding [Finite ι] {G : Subgroup (Equiv.Perm α)}
    (h : Γ→*G) (ρ : Γ→*Perm ι) (C : ι→Set α) (m : ι→ℕ)
    (hc : ∀g i,(h g).val '' C i=C (ρ g i)) (hm : ∀g i,m (ρ g i)=m i)
    (K : ℕ→ℕ) (emb : ∀i,ExteriorSetPalette G (C i) (m i)↪ Fin (K (m i))) :
    letI := (actualPaletteTransport h ρ C m hc hm).action
    letI := (ordinaryPaletteTransport ρ (fun i=>K (m i)) (fun g i=>congrArg K (hm g i))).action
    orbitRel.Quotient Γ (∀i,ExteriorSetPalette G (C i) (m i)) ↪
      orbitRel.Quotient Γ (∀i,Fin (K (m i))) := by
  classical
  let F := actualPaletteTransport h ρ C m hc hm
  let O := ordinaryPaletteTransport ρ (fun i=>K (m i)) (fun g i=>congrArg K (hm g i))
  letI := F.action
  letI := O.action
  letI (i : ι) : Finite (ExteriorSetPalette G (C i) (m i)) := Finite.of_injective (emb i) (emb i).injective
  let X := orbitRel.Quotient Γ (∀i,ExteriorSetPalette G (C i) (m i))
  let Y := orbitRel.Quotient Γ (∀i,Fin (K (m i)))
  have cmp : Nat.card X≤Nat.card Y := by
    apply twisted_orbit_count_le_arbitrary_group ρ _ _ emb (fun g i=>congrArg K (hm g i))
    · intro g i
      exact ⟨F.push g i (ρ g i) rfl,fun x=>F.translate_at g x i (ρ g i) rfl⟩
    · intro g x i
      exact congrArg Fin.val (O.translate_at g x i (ρ g i) rfl)
  letI : Fintype X := Fintype.ofFinite _
  letI : Fintype Y := Fintype.ofFinite _
  exact ((Fintype.equivFin X).toEmbedding.trans (Fin.castLEEmb
    (by simpa only [Nat.card_eq_fintype_card] using cmp))).trans (Fintype.equivFin Y).symm.toEmbedding

#print axioms actual_stabilizer_palette_embedding
end KiwiLean.R418
```

## `KiwiLean/R418/PointwisePermutationClosure.lean`

```lean
import KiwiLean.R418.ActualOrbitExtension
import KiwiLean.R418.FinitePalette
import Mathlib.Topology.Constructions

/-! Finite-pattern agreement closure is literally the pointwise closure
on permutations of a discrete set. It preserves all finite marked orbit
tests, so moving a representative by the closed quotient group can be
implemented by one member of the actual image on the required finite list. -/
namespace KiwiLean.R418
open Finset Filter Set
open scoped Topology
variable {α : Type*}

def finiteAgreementClosure (H : Subgroup (Equiv.Perm α)) : Subgroup (Equiv.Perm α) where
  carrier := {g | ∀ S : Finset α, ∃ h ∈ H, ∀ x ∈ S, h x=g x}
  one_mem' := fun _ => ⟨1,H.one_mem,fun _ _=>rfl⟩
  mul_mem' {g h} hg hh S := by
    obtain ⟨a,ha,amove⟩ := hg (S.map h.toEmbedding)
    obtain ⟨c,hc,cmove⟩ := hh S
    exact ⟨a*c,H.mul_mem ha hc,fun x hx=>(congrArg a (cmove x hx)).trans (amove _ (mem_map_of_mem h.toEmbedding hx))⟩
  inv_mem' {g} hg S := by
    obtain ⟨h,hh,hm⟩ := hg (S.map g.symm.toEmbedding)
    refine ⟨h⁻¹,H.inv_mem hh,?_⟩
    intro x hx
    apply h.injective
    change h (h.symm x)=h (g.symm x)
    rw [h.apply_symm_apply]
    exact (g.apply_symm_apply x).symm.trans (hm (g.symm x) (mem_map_of_mem g.symm.toEmbedding hx)).symm

lemma le_finiteAgreementClosure (H : Subgroup (Equiv.Perm α)) : H≤finiteAgreementClosure H :=
  fun h hh _ => ⟨h,hh,fun _ _=>rfl⟩

/-- The ambient space here is the true product function space. Restricting
its closure to permutations is exactly relative pointwise convergence;
non-bijective limits are not added to the permutation group. -/
theorem finiteAgreementClosure_iff_pointwise [TopologicalSpace α] [DiscreteTopology α]
    (H : Subgroup (Equiv.Perm α)) (g : Equiv.Perm α) :
    g∈finiteAgreementClosure H ↔ (g : α→α)∈closure ((fun h : Equiv.Perm α => (h : α→α)) '' (H : Set (Equiv.Perm α))) := by
  constructor
  · intro approx
    apply mem_closure_iff_nhds.mpr
    intro s hs
    rw [nhds_pi,Filter.mem_pi'] at hs
    obtain ⟨I,U,hU,inside⟩ := hs
    obtain ⟨h,hh,hmove⟩ := approx I
    exact ⟨h,inside (fun x hx => (hmove x hx).symm ▸ mem_of_mem_nhds (hU x)),h,hh,rfl⟩
  · intro incl S
    let U : Set (α→α) := (S : Set α).pi (fun x=>{g x})
    have op : IsOpen U := isOpen_set_pi S.finite_toSet (fun _ _=>isOpen_discrete _)
    have atG : (g : α→α)∈U := fun _ _=>rfl
    obtain ⟨f,inU,⟨h,hh,he⟩⟩ := mem_closure_iff_nhds.mp incl U (op.mem_nhds atG)
    subst f
    exact ⟨h,hh,fun x hx=>inU x hx⟩

theorem match_finiteAgreementClosure_iff (H : Subgroup (Equiv.Perm α)) (D : Finset α)
    {τ : Type*} [Fintype τ] (x y : τ→α) :
    MatchOrbit (finiteAgreementClosure H) D x y ↔ MatchOrbit H D x y := by
  classical
  constructor
  · rintro ⟨g,hg,hfix,hmatch⟩
    obtain ⟨h,hh,move⟩ := hg (D ∪ univ.image x)
    exact ⟨h,hh,fun d hd=>(move d (mem_union_left _ hd)).trans (hfix d hd),
      fun j=>(move _ (mem_union_right _ (mem_image_of_mem x (mem_univ j)))).trans (hmatch j)⟩
  · rintro ⟨h,hh,fix,move⟩
    exact ⟨h,le_finiteAgreementClosure H hh,fix,move⟩

theorem finiteAgreement_tuple_setoid (H : Subgroup (Equiv.Perm α)) (n : ℕ) :
    MulAction.orbitRel (finiteAgreementClosure H) (Fin n ↪ α)=MulAction.orbitRel H (Fin n ↪ α) := by
  apply Setoid.ext
  intro x y
  constructor
  · rintro ⟨g,hg⟩
    have cl : MatchOrbit (finiteAgreementClosure H) ∅ (y : Fin n→α) x := ⟨g.val,g.property,by simp,fun i=>DFunLike.congr_fun hg i⟩
    obtain ⟨h,hh,_,move⟩ := (match_finiteAgreementClosure_iff H ∅ y x).mp cl
    exact ⟨⟨h,hh⟩,Function.Embedding.ext move⟩
  · rintro ⟨h,hh⟩
    exact ⟨⟨h.val,le_finiteAgreementClosure H h.property⟩,hh⟩

/-- Thus one can count with the closed quotient but align using actual
images, with no change in even one coefficient. -/
theorem finiteAgreement_count (H : Subgroup (Equiv.Perm α)) (n : ℕ) :
    Nat.card (TupleOrbits (finiteAgreementClosure H) α n)=Nat.card (TupleOrbits H α n) :=
  congrArg (fun r : Setoid (Fin n ↪ α) => Nat.card (Quotient r)) (finiteAgreement_tuple_setoid H n)

#print axioms finiteAgreementClosure_iff_pointwise
#print axioms match_finiteAgreementClosure_iff
#print axioms finiteAgreement_count
end KiwiLean.R418
```

## `KiwiLean/R418/OccupiedSetPattern.lean`

```lean
import KiwiLean.R418.DecorationGraphs
import KiwiLean.R418.IntrinsicPaletteActions
import KiwiLean.R418.PointwisePermutationClosure

/-! Patterns of real component occupancies. Tags are positive sizes
minus one. A stabilizer fixes the *entire* unnumbered size pattern,
permuting its finitely many sites by its actual component action. -/
namespace KiwiLean.R418.OccupiedSetPattern
open Finset MulAction
variable {α β T : Type*} {G : Subgroup (Equiv.Perm α)}

noncomputable def piece (π : α→β) (s : Finset α) (c : β) : Finset α := by
  classical exact s.filter (fun x=>π x=c)

@[simp] theorem mem_piece {π : α→β} {s : Finset α} {c : β} {x : α} :
    x∈piece π s c ↔ x∈s ∧ π x=c := by classical exact mem_filter

noncomputable def shape (π : α→β) (s : Finset α) : DecorationGraph β ℕ := by
  classical exact ⟨(s.image π).image (fun c=>(c,(piece π s c).card-1))⟩

theorem mem_shape (π : α→β) (s : Finset α) (c : β) (k : ℕ) :
    (c,k)∈(shape π s).graph ↔ (piece π s c).card=k+1 := by
  classical
  constructor
  · intro h
    obtain ⟨d,hd,he⟩ := mem_image.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    have := card_pos.mpr (show (piece π s (π x)).Nonempty from ⟨x,mem_piece.mpr ⟨hx,rfl⟩⟩)
    omega
  · intro h
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0<(piece π s c).card by omega)
    obtain ⟨hs,rfl⟩ := mem_piece.mp hx
    refine mem_image.mpr ⟨π x,mem_image_of_mem π hs,?_⟩
    simp [h]

theorem shape_functional (π : α→β) (s : Finset α) {c : β} {a b : ℕ}
    (ha : (c,a)∈(shape π s).graph) (hb : (c,b)∈(shape π s).graph) : a=b :=
  Nat.succ.inj (((mem_shape π s c a).mp ha).symm.trans ((mem_shape π s c b).mp hb))

theorem shape_weight (π : α→β) (s : Finset α) :
    (shape π s).wt (fun k=>k+1)=s.card := by
  classical
  unfold DecorationGraph.wt shape
  rw [sum_image (by intro a _ b _ he; exact congrArg Prod.fst he)]
  have row (c) (hc:c∈s.image π) : (piece π s c).card-1+1=(piece π s c).card := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    exact Nat.sub_add_cancel (card_pos.mpr ⟨x,mem_piece.mpr ⟨hx,rfl⟩⟩)
  exact (sum_congr rfl row).trans (card_eq_sum_card_fiberwise (s:=s) (t:=s.image π) (f:=π)
    (fun _ hx=>mem_image_of_mem π hx)).symm

def cells (π : α→β) (c : β) := {x |π x=c}

theorem cell_image (π : α→β) (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (g : G) (c : β) : g.val '' cells π c=cells π (ρ g c) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (commute g y).trans (congrArg (ρ g) hy)
  · intro hx
    refine ⟨g.val.symm x,?_,g.val.apply_symm_apply x⟩
    apply (ρ g).injective
    exact (commute g (g.val.symm x)).symm.trans ((congrArg π (g.val.apply_symm_apply x)).trans hx)

theorem piece_translate (π : α→β) (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (g : G) (s : Finset α) (c : β) :
    (piece π s c).map g.val.toEmbedding=piece π (s.map g.val.toEmbedding) (ρ g c) := by
  ext x
  obtain ⟨y,rfl⟩ := g.val.surjective x
  have mem (a : Finset α) : g.val y∈a.map g.val.toEmbedding ↔ y∈a := Finset.mem_map' g.val.toEmbedding
  simp only [mem,mem_piece,commute,Equiv.apply_eq_iff_eq]

theorem shape_translate (π : α→β) (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (g : G) (s : Finset α) : (shape π s).change (ρ g)=shape π (s.map g.val.toEmbedding) := by
  apply (DecorationGraph.change_ext _ _ _).mpr
  intro c k
  rw [mem_shape,mem_shape,←piece_translate π ρ commute,card_map]

/-- True shape stabilizer, not merely an abstract subgroup of finite
permutations which may fail to lift on the occupied sites. -/
def stabilizerOf (ρ : G→*Equiv.Perm β) (r : DecorationGraph β ℕ) : Subgroup G where
  carrier := {g | ∀c k,(c,k)∈r.graph ↔ (ρ g c,k)∈r.graph}
  one_mem' := by simp
  mul_mem' {g h} hg hh c k := by simpa only [map_mul,Equiv.Perm.mul_apply] using (hh c k).trans (hg (ρ h c) k)
  inv_mem' {g} hg c k := by simpa using (hg ((ρ g).symm c) k).symm

def sitePerm (ρ : G→*Equiv.Perm β) (r : DecorationGraph β ℕ) (g : stabilizerOf ρ r) : Equiv.Perm r.graph :=
  ((ρ g.val).prodCongr (Equiv.refl ℕ)).subtypeEquiv (fun i=>g.property i.1 i.2)

def sites (ρ : G→*Equiv.Perm β) (r : DecorationGraph β ℕ) : stabilizerOf ρ r→*Equiv.Perm r.graph where
  toFun := sitePerm ρ r
  map_one' := Equiv.ext (fun i=>Subtype.ext (Prod.ext (by simp [sitePerm]) rfl))
  map_mul' g h := Equiv.ext (fun i=>Subtype.ext (Prod.ext (by
    change ρ (g.val*h.val) i.val.1=ρ g.val (ρ h.val i.val.1)
    rw [map_mul,Equiv.Perm.mul_apply]) rfl))

abbrev C (π : α→β) {r : DecorationGraph β ℕ} (i : r.graph) := cells π i.val.1
abbrev m {r : DecorationGraph β ℕ} (i : r.graph) := i.val.2+1

noncomputable def raw (π : α→β) {r : DecorationGraph β ℕ} (s : Finset α) (hs : shape π s=r)
    (i : r.graph) : LocalSets (C π i) (m i) :=
  ⟨⟨piece π s i.val.1,(mem_shape π s i.val.1 i.val.2).mp (by simpa only [hs] using i.property)⟩,fun _ hx=>(mem_piece.mp hx).2⟩

noncomputable def colours (G : Subgroup (Equiv.Perm α)) (π : α→β) {r : DecorationGraph β ℕ}
    (s : Finset α) (hs : shape π s=r) : (i : r.graph)→ExteriorSetPalette G (C π i) (m i) :=
  fun i=>Quotient.mk _ (raw π s hs i)

def twists (π : α→β) (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (r : DecorationGraph β ℕ) : PaletteTransport (sites ρ r) (fun i=>ExteriorSetPalette G (C π i) (m i)) :=
  actualPaletteTransport (stabilizerOf ρ r).subtype (sites ρ r) (C π) m
    (fun g i=>cell_image π ρ commute g.val i.val.1) (fun _ _=>rfl)

def ordinary (ρ : G→*Equiv.Perm β) (K : ℕ→ℕ) (r : DecorationGraph β ℕ) :
    PaletteTransport (sites ρ r) (fun i=>Fin (K (m i))) :=
  ordinaryPaletteTransport (sites ρ r) (fun i=>K (m i)) (fun _ _=>rfl)

#print axioms shape_translate
#print axioms shape_weight
end KiwiLean.R418.OccupiedSetPattern
```

## `KiwiLean/R418/TrueSetDecorations.lean`

```lean
import KiwiLean.R418.OccupiedSetPattern
import KiwiLean.R418.ActualOrbitExtension

/-! Reconstruction and numerical untwisting over a genuine fixed
component-size pattern. Density of the closed quotient is used only
on the finite list of sites of an ordinary decoration. -/
namespace KiwiLean.R418.OccupiedSetPattern
open Finset MulAction
variable {α β : Type*} {G : Subgroup (Equiv.Perm α)}

theorem fixes_shape (π : α→β) (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    {r : DecorationGraph β ℕ} (g : stabilizerOf ρ r) {s : Finset α} (hs : shape π s=r) :
    shape π (s.map g.val.val.toEmbedding)=r := by
  rw [←shape_translate π ρ commute,hs]
  exact (DecorationGraph.change_ext _ _ _).mpr g.property

theorem colours_translate (π : α→β) (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    {r : DecorationGraph β ℕ} (g : stabilizerOf ρ r) (s : Finset α) (hs : shape π s=r) :
    (twists π ρ commute r).translate g (colours G π s hs) =
      colours G π (s.map g.val.val.toEmbedding) (fixes_shape π ρ commute g hs) := by
  funext j
  obtain ⟨i,ei⟩ := (sites ρ r g).surjective j
  subst j
  rw [PaletteTransport.translate_at _ _ _ i _ rfl]
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  apply Subtype.ext
  exact piece_translate π ρ commute g.val s i.val.1

theorem exists_site (π : α→β) {r : DecorationGraph β ℕ} (s : Finset α) (hs : shape π s=r)
    {x : α} (hx : x∈s) : ∃i : r.graph,x∈(raw π s hs i).val.val := by
  classical
  have pos : 0<(piece π s (π x)).card := card_pos.mpr ⟨x,mem_piece.mpr ⟨hx,rfl⟩⟩
  let k := (piece π s (π x)).card-1
  have tag : (π x,k)∈r.graph := hs ▸ (mem_shape π s (π x) k).mpr (by dsimp only [k]; omega)
  exact ⟨⟨(π x,k),tag⟩,mem_piece.mpr ⟨hx,rfl⟩⟩

theorem site_disjoint (π : α→β) {r : DecorationGraph β ℕ} (s : Finset α) (hs : shape π s=r)
    (i j : r.graph) (ij : i≠j) : Disjoint (C π i) (C π j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  apply ij
  have c : i.val.1=j.val.1 := hi.symm.trans hj
  have t : (i.val.1,j.val.2)∈(shape π s).graph := by rw [hs,c]; exact j.property
  exact Subtype.ext (Prod.ext c (shape_functional π s (hs ▸ i.property) t))

/-- If all true local types match, alignment can be lifted by successively
fixing the other finite pieces. The conclusion is a real ambient
automorphism, not an automorphism of the finite induced substructure. -/
theorem match_colours (π : α→β) {r : DecorationGraph β ℕ} (s t : Finset α) (hs : shape π s=r) (ht : shape π t=r)
    (eq : colours G π s hs=colours G π t ht) : ∃g : G,s.map g.val.toEmbedding=t := by
  classical
  let u (i : r.graph) := (raw π s hs i).val.val
  let v (i : r.graph) := (raw π t ht i).val.val
  have e (i : r.graph) : ExteriorSetTypeEq G (C π i) (u i) (v i) := Quotient.exact (congrFun eq i)
  obtain ⟨g,hg,moves⟩ := assemble_set_types G (C π) (site_disjoint π s hs) u v
    (fun i=>(raw π s hs i).property) (fun i=>(raw π t ht i).property) e
  refine ⟨⟨g,hg⟩,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    obtain ⟨i,inside⟩ := exists_site π s hs hy
    exact (mem_piece.mp ((moves i _).mp ⟨y,inside,rfl⟩)).1
  · intro hx
    obtain ⟨i,inside⟩ := exists_site π t ht hx
    obtain ⟨y,hy,hit⟩ := (moves i _).mpr inside
    exact mem_map.mpr ⟨y,(mem_piece.mp hy).1,hit⟩

/-- All sizes are measured with their true total source weight. -/
abbrev Tag (K : ℕ→ℕ) := (j : ℕ) × Fin (K (j+1))

noncomputable def paint {K : ℕ→ℕ} (r : DecorationGraph β ℕ) (u : ∀i : r.graph,Fin (K (m i))) :
    DecorationGraph β (Tag K) := by
  classical exact ⟨univ.image (fun i : r.graph=>(i.val.1,⟨i.val.2,u i⟩))⟩

theorem mem_paint {K : ℕ→ℕ} (r : DecorationGraph β ℕ) (u : ∀i : r.graph,Fin (K (m i)))
    (c : β) (j : ℕ) (k : Fin (K (j+1))) :
    (c,⟨j,k⟩)∈(paint r u).graph ↔ ∃h : (c,j)∈r.graph,u ⟨(c,j),h⟩=k := by
  classical
  constructor
  · intro h
    obtain ⟨⟨⟨d,l⟩,hi⟩,_,eq⟩ := mem_image.mp h
    obtain ⟨rfl,he⟩ := Prod.mk.inj eq
    obtain rfl : l=j := congrArg Sigma.fst he
    exact ⟨hi,sigma_mk_injective (β:=fun j=>Fin (K (j+1))) (i:=l) he⟩
  · rintro ⟨h,rfl⟩
    exact mem_image_of_mem _ (mem_univ (⟨(c,j),h⟩ : r.graph))

theorem paint_wt {K : ℕ→ℕ} (r : DecorationGraph β ℕ) (u : ∀i : r.graph,Fin (K (m i))) :
    (paint r u).wt (fun t=>t.1+1)=r.wt (fun j=>j+1) := by
  classical
  unfold DecorationGraph.wt paint
  rw [sum_image (by
    intro i _ j _ he
    exact Subtype.ext (Prod.ext (congrArg (fun p : β×Tag K=>p.1) he) (congrArg (fun p : β×Tag K=>p.2.1) he)))]
  exact sum_coe_sort (s:=r.graph) (f:=fun i=>i.2+1)

/-- Any actual transport between the two painted graphs first matches
their entire size patterns; within a fixed pattern it is thus in the
true size-preserving setwise stabilizer, with its ordinary colour values
unchanged at every site. -/
theorem paint_shape_move {K : ℕ→ℕ} {a b : DecorationGraph β ℕ}
    (u : ∀i : a.graph,Fin (K (m i))) (v : ∀j : b.graph,Fin (K (m j))) (e : Equiv.Perm β)
    (eq : (paint a u).change e=paint b v) :
    a.change e=b := by
  apply (DecorationGraph.change_ext _ _ _).mpr
  intro c j
  have good := (DecorationGraph.change_ext _ _ _).mp eq
  constructor
  · intro h
    let k := u ⟨(c,j),h⟩
    exact ((mem_paint b v (e c) j k).mp ((good c ⟨j,k⟩).mp ((mem_paint a u c j k).mpr ⟨h,rfl⟩))).choose
  · intro h
    let k := v ⟨(e c,j),h⟩
    exact ((mem_paint a u c j k).mp ((good c ⟨j,k⟩).mpr ((mem_paint b v (e c) j k).mpr ⟨h,rfl⟩))).choose

theorem paint_lift (ρ : G→*Equiv.Perm β) {K : ℕ→ℕ} {a b : DecorationGraph β ℕ}
    (u : ∀i : a.graph,Fin (K (m i))) (v : ∀j : b.graph,Fin (K (m j))) {e : Equiv.Perm β}
    (close : e∈finiteAgreementClosure ρ.range) (eq : (paint a u).change e=paint b v) :
    ∃g : G,(paint a u).change (ρ g)=paint b v := by
  classical
  let S := (paint a u).graph.image Prod.fst
  obtain ⟨h,⟨g,rfl⟩,agree⟩ := close S
  refine ⟨g,?_⟩
  rw [←eq]
  apply DecorationGraph.ext
  ext p
  constructor
  · intro hp
    obtain ⟨a,ha,he⟩ := mem_map.mp hp
    exact mem_map.mpr ⟨a,ha,(congrArg (fun z=>(z,a.2)) (agree a.1 (mem_image_of_mem Prod.fst ha)).symm).trans he⟩
  · intro hp
    obtain ⟨a,ha,he⟩ := mem_map.mp hp
    exact mem_map.mpr ⟨a,ha,(congrArg (fun z=>(z,a.2)) (agree a.1 (mem_image_of_mem Prod.fst ha))).trans he⟩

theorem same_paint (ρ : G→*Equiv.Perm β) (r : DecorationGraph β ℕ) (K : ℕ→ℕ)
    (u v : ∀i : r.graph,Fin (K (m i))) {g : G} (eq : (paint r u).change (ρ g)=paint r v) :
    ∃ f : stabilizerOf ρ r,(ordinary ρ K r).translate f u=v := by
  have valid := (DecorationGraph.change_ext _ _ _).mp (paint_shape_move u v _ eq)
  let f : stabilizerOf ρ r := ⟨g,valid⟩
  refine ⟨f,funext (fun j=>?_)⟩
  obtain ⟨i,ei⟩ := (sites ρ r f).surjective j
  subst j
  rw [PaletteTransport.translate_at _ _ _ i _ rfl]
  have hit := (DecorationGraph.change_ext _ _ _).mp eq i.val.1 (⟨i.val.2,u i⟩ : Tag K)
  obtain ⟨hv,he⟩ := (mem_paint _ _ _ _ _).mp (hit.mp ((mem_paint _ _ _ _ _).mpr ⟨i.property,rfl⟩))
  exact Fin.ext ((congrArg Fin.val he).symm)

#print axioms match_colours
#print axioms paint_lift
end KiwiLean.R418.OccupiedSetPattern
```

## `KiwiLean/R418/SetOrbitDecorationEmbedding.lean`

```lean
import KiwiLean.R418.TrueSetDecorations

/-! The global §8 twisting comparison, for any equivariant partition
with the supplied *local* exterior bounds. The single embedding preserves
total size exactly. No assumption on growth, on a global decoration
count, or on independent lifts of component motions is made. -/
namespace KiwiLean.R418.OccupiedSetPattern
open Finset MulAction
variable {α β : Type*} [DecidableEq α] {G : Subgroup (Equiv.Perm α)}

private abbrev X (G : Subgroup (Equiv.Perm α)) := (n : ℕ) × SetOrbits G α n
private noncomputable def data (x : X G) : Finset α := x.2.out.val
private abbrev B (ρ : G→*Equiv.Perm β) := DecorationGraph.Orbits ρ.range ℕ

private noncomputable def base (π : α→β) (ρ : G→*Equiv.Perm β) (x : X G) : B ρ := Quotient.mk _ (shape π (data x))

private theorem original_eq {x y : X G} (g : G) (eq : (data y).map g.val.toEmbedding=data x) : x=y := by
  obtain ⟨n,a⟩ := x
  obtain ⟨l,b⟩ := y
  have n_eq : l=n := by
    calc l = (data ⟨l,b⟩).card := b.out.property.symm
         _ = ((data ⟨l,b⟩).map g.val.toEmbedding).card := (Finset.card_map _).symm
         _ = (data ⟨n,a⟩).card := congrArg Finset.card eq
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

private noncomputable def align (π : α→β) (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (q : B ρ) (x : {o : X G //base π ρ o=q}) :
    {g : G // shape π ((data x.val).map g.val.toEmbedding)=q.out} := by
  have eq : Quotient.mk (orbitRel ρ.range (DecorationGraph β ℕ)) q.out=Quotient.mk _ (shape π (data x.val)) :=
    q.out_eq.trans x.property.symm
  apply Classical.choice
  obtain ⟨g,hg⟩ := Quotient.exact eq
  obtain ⟨h,hh⟩ := g.property
  exact ⟨⟨h,by rw [←shape_translate π ρ commute,hh];exact hg⟩⟩

private abbrev Twisted (π : α→β) (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x)) (r : DecorationGraph β ℕ) :=
  @Quotient _ (@orbitRel (stabilizerOf ρ r) ((i : r.graph)→ExteriorSetPalette G (C π i) (m i)) _ (twists π ρ commute r).action)

private abbrev Untwisted (ρ : G→*Equiv.Perm β) (K : ℕ→ℕ) (r : DecorationGraph β ℕ) :=
  @Quotient _ (@orbitRel (stabilizerOf ρ r) ((i : r.graph)→Fin (K (m i))) _ (ordinary ρ K r).action)

private noncomputable def injectedFibre (π : α→β) (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (q : B ρ) : {x : X G //base π ρ x=q} ↪ Twisted π ρ commute q.out := by
  classical
  letI := (twists π ρ commute q.out).action
  let a := align π ρ commute q
  let U (x : {o : X G //base π ρ o=q}) := (data x.val).map (a x).val.val.toEmbedding
  let code (x : {o : X G //base π ρ o=q}) : Twisted π ρ commute q.out := Quotient.mk _ (colours G π (U x) (a x).property)
  refine ⟨code,?_⟩
  intro x y he
  obtain ⟨g,hg⟩ := Quotient.exact he
  have cm : colours G π ((U y).map g.val.val.toEmbedding) (fixes_shape π ρ commute g (a y).property)=
      colours G π (U x) (a x).property :=
    (colours_translate π ρ commute g (U y) (a y).property).symm.trans hg
  obtain ⟨k,hk⟩ := match_colours π _ _ _ _ cm
  let f : G := (a x).val⁻¹*k*g.val*(a y).val
  apply Subtype.ext
  apply original_eq f
  have step := congrArg (fun s : Finset α=>s.map (a x).val.val.symm.toEmbedding) hk
  change (((((data y.val).map (a y).val.val.toEmbedding).map g.val.val.toEmbedding).map k.val.toEmbedding).map (a x).val.val.symm.toEmbedding)=
    (((data x.val).map (a x).val.val.toEmbedding).map (a x).val.val.symm.toEmbedding) at step
  simp only [Finset.map_map] at step
  have back : (a x).val.val.toEmbedding.trans (a x).val.val.symm.toEmbedding=Function.Embedding.refl α :=
    Function.Embedding.ext (fun v=>(a x).val.val.symm_apply_apply v)
  rw [back,Finset.map_refl] at step
  exact step

private noncomputable def stripTwist (π : α→β) (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (K : ℕ→ℕ) (emb : ∀c j,ExteriorSetPalette G (cells π c) j↪Fin (K j)) (r : DecorationGraph β ℕ) :
    Twisted π ρ commute r ↪ Untwisted ρ K r :=
  actual_stabilizer_palette_embedding (stabilizerOf ρ r).subtype (sites ρ r) (C π) m
    (fun g i=>cell_image π ρ commute g.val i.val.1) (fun _ _=>rfl) K (fun i=>emb i.val.1 (m i))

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

/-- The true n-set orbits inject simultaneously into the closed
quotient's ordinary decoration orbits with the right weight, despite
the arbitrary local labellings used only in the Burnside upper bound. -/
theorem setOrbit_decoration_embedding (G : Subgroup (Equiv.Perm α)) (π : α→β) (ρ : G→*Equiv.Perm β)
    (commute : ∀(g:G) x,π (g.val x)=ρ g (π x)) (K : ℕ→ℕ)
    (emb : ∀c j,ExteriorSetPalette G (cells π c) j↪Fin (K j)) :
    ∃E : ((n : ℕ)× SetOrbits G α n) ↪ DecorationGraph.Orbits (finiteAgreementClosure ρ.range) (Tag K),
      ∀x,DecorationGraph.orbitWt (finiteAgreementClosure ρ.range) (fun t : Tag K=>t.1+1) (E x)=x.1 := by
  classical
  let F (q : B ρ) := (injectedFibre π ρ commute q).trans (stripTwist π ρ commute K emb q.out)
  let code := (Equiv.sigmaFiberEquiv (base π ρ)).symm.toEmbedding.trans
    ((Function.Embedding.refl (B ρ)).sigmaMap (β':=fun q : B ρ=>Untwisted ρ K q.out) F)
  refine ⟨code.trans (joinPaint ρ K),?_⟩
  intro x
  change (paint (code x).1.out (code x).2.out).wt (fun t=>t.1+1)=x.1
  rw [paint_wt,DecorationGraph.wt_out]
  exact (shape_weight π (data x)).trans x.2.out.property

#print axioms setOrbit_decoration_embedding
end KiwiLean.R418.OccupiedSetPattern
```

## `KiwiLean/R418/UnlabelledAssemblyEndpoint.lean`

```lean
import KiwiLean.R418.CellularDecorationSeries
import KiwiLean.R418.SetOrbitDecorationEmbedding
import KiwiLean.R418.NormalizedOrbitBounds

/-! The full discrete and analytic assembly of the ordinary set series
on an actual equivariant partition with finite exterior palettes. -/
namespace KiwiLean.R418
open Filter Finset OccupiedSetPattern
open scoped NNReal ENNReal Topology
variable {α β : Type*} [DecidableEq α]

/-- §8, ordinary-weight sum majorization and the cellular induction for
an arbitrary equivariant partition into actual exterior types. -/
theorem partition_set_series_of_cellular (G : Subgroup (Equiv.Perm α)) (π : α→β) (ρ : G→*Equiv.Perm β)
    (commute : ∀(g:G) x,π (g.val x)=ρ g (π x)) (oligo : ∀n,Finite (SetOrbits G α n)) (K : ℕ→ℕ)
    (emb : ∀c j,ExteriorSetPalette G (cells π c) j↪Fin (K j))
    (classed : CellularGenerated (finiteAgreementClosure ρ.range)) (z : ℝ≥0) (hz : z<1)
    (localSum : Summable (fun j : ℕ=>(K j:ℝ≥0)*z^j)) :
    Summable (fun n : ℕ=>setOrbitSeq G α n*z^n) := by
  classical
  let w (t : Tag K) := t.1+1
  have row (j : ℕ) : (∑' t : Fin (K (j+1)),(z:ℝ)^(j+1))=(K (j+1):ℝ)*(z:ℝ)^(j+1) := by
    simp [tsum_fintype,nsmul_eq_mul]
  have sg : Summable (fun j : ℕ=>(K j:ℝ)*(z:ℝ)^j) := by simpa using NNReal.summable_coe.mpr localSum
  have tagSum : Summable (fun t : Tag K=>(z:ℝ)^(w t)) :=
    (summable_sigma_of_nonneg (f:=fun t : Tag K=>(z:ℝ)^w t) (fun _=>pow_nonneg z.2 _)).mpr
      ⟨fun _=>Summable.of_finite,((summable_nat_add_iff 1).mpr sg).congr (fun j=>(row j).symm)⟩
  have S := DecorationGraph.cellular_series classed w (fun _=>Nat.succ_pos _) z.2 (show (z:ℝ)<1 from hz) tagSum
  obtain ⟨E,wt⟩ := setOrbit_decoration_embedding G π ρ commute K emb
  let X := (n : ℕ) × SetOrbits G α n
  have sx : Summable (fun o : X=>(z:ℝ)^o.1) :=
    (S.comp_injective E.injective).congr (fun x=>congrArg ((z:ℝ)^·) (wt x))
  have ord := ((summable_sigma_of_nonneg (f:=fun o : X=>(z:ℝ)^o.1) (fun _=>pow_nonneg z.2 _)).mp sx).2
  apply NNReal.summable_coe.mp
  apply ord.congr
  intro n
  let : Finite (SetOrbits G α n) := oligo n
  let : Fintype (SetOrbits G α n) := Fintype.ofFinite _
  simp [setOrbitSeq,tsum_fintype,Nat.card_eq_fintype_card,nsmul_eq_mul]

#print axioms partition_set_series_of_cellular
end KiwiLean.R418
```
