# R418: the actual unlabelled reduction (source checkpoint)

**Not a verification claim.** These are work-in-progress Lean sources for the true twisting comparison, for the finite-component case, and for the reduction of the general unlabelled Cameron limit to BBH/Bodor on the infinite *countable closed component action*. This mathematical input does not assume an orbit sum or limit for the original group. Countable reduction, ruled-out singleton orders, quantitative component palettes and the anchored shuffle live in separate modules. In particular these files are not advertised as ready to compile together or as a complete pin of every dependency.

The independent ordinary-colour structural induction and its true wreath inventory and infinite-stabilizer Burnside inputs are [already strictly checked](R418-cellular-decorations-strict.md). In the new reduction, local palette labels are the quotients by genuine finite-exterior matching, not independently numbered values assumed to move equivariantly. The same stabilizer chooses both sides of the comparison. The encoding of positive size and colour survives all real component moves and preserves the total original set size.

## `KiwiLean/R418/OrbitFiberAssembly.lean`

SHA-256: `ec244f9b34e9abc86c35ceb13708b5b86555f45334bbc4bea92706964567a21e`

```lean
import Mathlib.GroupTheory.GroupAction.Hom
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Logic.Equiv.Sum

/-! Decompose genuine global orbits over support-pattern orbits. For a
representative of each support, its fibre is acted on by the *actual*
setwise stabilizer; no global section is supposed equivariant. -/
namespace KiwiLean.R418
open MulAction
variable {G X Y X' : Type*} [Group G] [MulAction G X] [MulAction G Y] [MulAction G X']

@[ext] structure OrbitFiber (p : X →[G] Y) (y : Y) where
  val : X
  over : p val=y

instance fiberStabilizerAction (p : X →[G] Y) (y : Y) : MulAction (stabilizer G y) (OrbitFiber p y) where
  smul g x := ⟨g.val • x.val,(map_smul p _ _).trans ((congrArg (g.val • ·) x.over).trans g.property)⟩
  one_smul x := OrbitFiber.ext (one_smul _ _)
  mul_smul g h x := OrbitFiber.ext (mul_smul g.val h.val x.val)

abbrev FiberOrbit (p : X →[G] Y) (y : Y) := orbitRel.Quotient (stabilizer G y) (OrbitFiber p y)

def baseOrbitMap (p : X →[G] Y) : orbitRel.Quotient G X → orbitRel.Quotient G Y :=
  Quotient.map p (by intro x y he; obtain ⟨g,hg⟩ := he; exact ⟨g,(map_smul p g y).symm.trans (congrArg p hg)⟩)

def forgetFiberOrbit (p : X →[G] Y) (y : Y) : FiberOrbit p y→orbitRel.Quotient G X :=
  Quotient.map OrbitFiber.val (by intro x z hex; obtain ⟨g,hg⟩ := hex; exact ⟨g.val,congrArg OrbitFiber.val hg⟩)

private theorem forget_base (p : X →[G] Y) (y : Y) (o : FiberOrbit p y) :
    baseOrbitMap p (forgetFiberOrbit p y o)=Quotient.mk _ y := by
  induction o using Quotient.inductionOn with
  | _ x => exact congrArg (Quotient.mk (orbitRel G Y)) x.over

private theorem forget_injective (p : X →[G] Y) (y : Y) : Function.Injective (forgetFiberOrbit p y) := by
  intro a b eq
  induction a using Quotient.inductionOn with
  | _ x =>
    induction b using Quotient.inductionOn with
    | _ v =>
      obtain ⟨g,hg⟩ := Quotient.exact (show Quotient.mk (orbitRel G X) x.val=Quotient.mk _ v.val from eq)
      have stabilizes : g ∈ stabilizer G y := by
        change g • y=y
        exact (congrArg (g • ·) v.over).symm.trans ((map_smul p g v.val).symm.trans ((congrArg p hg).trans x.over))
      exact Quotient.sound ⟨⟨g,stabilizes⟩,OrbitFiber.ext hg⟩

/-- Equivalence, even with empty fibres and infinite groups or domains. -/
noncomputable def stabilizerFiberOrbits (p : X →[G] Y) :
    ((o : orbitRel.Quotient G Y) × FiberOrbit p o.out) ≃ orbitRel.Quotient G X := by
  let send (w : (o : orbitRel.Quotient G Y) × FiberOrbit p o.out) := forgetFiberOrbit p w.1.out w.2
  apply Equiv.ofBijective send
  constructor
  · rintro ⟨q,a⟩ ⟨r,b⟩ h
    have H := congrArg (baseOrbitMap p) h
    change baseOrbitMap p (forgetFiberOrbit p q.out a)=baseOrbitMap p (forgetFiberOrbit p r.out b) at H
    rw [forget_base,forget_base,Quotient.out_eq,Quotient.out_eq] at H
    subst r
    exact congrArg (Sigma.mk q) (forget_injective p q.out h)
  · intro o
    induction o using Quotient.inductionOn with
    | _ x =>
      let q := Quotient.mk (orbitRel G Y) (p x)
      obtain ⟨g,hg⟩ := Quotient.exact (show Quotient.mk (orbitRel G Y) q.out=Quotient.mk _ (p x) from q.out_eq)
      let a : OrbitFiber p q.out := ⟨g • x,(map_smul p g x).trans hg⟩
      exact ⟨⟨q,Quotient.mk _ a⟩,Quotient.sound ⟨g,rfl⟩⟩

/-- An orbit comparison on each actual stabilizer fibre gives an orbit
comparison on the whole group; no choices of palette numberings need
to commute between distinct support-orbits. -/
noncomputable def orbitEmbeddingOfFibers (p : X →[G] Y) (q : X' →[G] Y)
    (inj : ∀y, FiberOrbit p y↪FiberOrbit q y) : orbitRel.Quotient G X↪orbitRel.Quotient G X' := by
  let lift : ((o : orbitRel.Quotient G Y) × FiberOrbit p o.out) ↪ ((o : orbitRel.Quotient G Y) × FiberOrbit q o.out) :=
    ⟨fun w=>⟨w.1,inj _ w.2⟩,by
      rintro ⟨s,a⟩ ⟨t,b⟩ he
      obtain rfl : s=t := congrArg Sigma.fst he
      exact congrArg (Sigma.mk s) ((inj s.out).injective (sigma_mk_injective he))⟩
  exact (stabilizerFiberOrbits p).symm.toEmbedding.trans (lift.trans (stabilizerFiberOrbits q).toEmbedding)

#print axioms stabilizerFiberOrbits
#print axioms orbitEmbeddingOfFibers
end KiwiLean.R418
```

## `KiwiLean/R418/IntrinsicPaletteActions.lean`

SHA-256: `ad081ac74849f30582ac8c5bceb2716b676e5b1e6e481b8bd8aeb38de5face43`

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

## `KiwiLean/R418/OccupiedSetPattern.lean`

SHA-256: `5d57d2b035a8e6d76d317229e07f610ca7d3b70c99366df110dd6a4091d10e9b`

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
    obtain ⟨x,hx⟩ := card_pos.mp (h ▸ Nat.succ_pos k)
    obtain ⟨hs,rfl⟩ := mem_piece.mp hx
    refine mem_image.mpr ⟨π x,mem_image_of_mem π hs,?_⟩
    simp [h]

theorem shape_functional (π : α→β) (s : Finset α) {c : β} {a b : ℕ}
    (ha : (c,a)∈(shape π s).graph) (hb : (c,b)∈(shape π s).graph) : a=b :=
  Nat.succ.inj (((mem_shape π s c a).mp ha).symm.trans ((mem_shape π s c b).mp hb))

theorem shape_weight (π : α→β) (s : Finset α) :
    (shape π s).wt (fun k=>k+1)=s.card := by
  classical
  change (∑ p ∈ (s.image π).image (fun c=>(c,(piece π s c).card-1)),p.2+1)=s.card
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
  rw [mem_map',mem_piece,mem_piece,mem_map',commute,Equiv.apply_eq_iff_eq]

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
  map_mul' g h := Equiv.ext (fun i=>Subtype.ext (Prod.ext (by simp [sitePerm]) rfl))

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

SHA-256: `59f57aa47923d7439396f68dd4ea8843bb4870dfba9566ea7a6676261e4e062e`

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
    exact ⟨hi,sigma_mk_injective he⟩
  · rintro ⟨h,rfl⟩
    exact mem_image_of_mem _ (mem_univ (⟨(c,j),h⟩ : r.graph))

theorem paint_wt {K : ℕ→ℕ} (r : DecorationGraph β ℕ) (u : ∀i : r.graph,Fin (K (m i))) :
    (paint r u).wt (fun t=>t.1+1)=r.wt (fun j=>j+1) := by
  classical
  change (∑p∈univ.image (fun i : r.graph=>(i.val.1,(⟨i.val.2,u i⟩ : Tag K))),p.2.1+1)=_
  rw [sum_image (by
    intro i _ j _ he
    exact Subtype.ext (Prod.ext (congrArg Prod.fst he) (congrArg (fun p : β×Tag K=>p.2.1) he)))]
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
    exact mem_map.mpr ⟨a,ha,(Prod.ext (agree a.1 (mem_image_of_mem Prod.fst ha)).symm rfl).trans he⟩
  · intro hp
    obtain ⟨a,ha,he⟩ := mem_map.mp hp
    exact mem_map.mpr ⟨a,ha,(Prod.ext (agree a.1 (mem_image_of_mem Prod.fst ha)) rfl).trans he⟩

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

SHA-256: `808d5c92f3bcd56745ca4c14cc7a6210e354c55c50a8b36c98d35adb01d101d3`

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
private def data (x : X G) : Finset α := x.2.out.val
private abbrev B (ρ : G→*Equiv.Perm β) := DecorationGraph.Orbits ρ.range ℕ

private def base (π : α→β) (ρ : G→*Equiv.Perm β) (x : X G) : B ρ := Quotient.mk _ (shape π (data x))

private theorem original_eq {x y : X G} (g : G) (eq : (data y).map g.val.toEmbedding=data x) : x=y := by
  obtain ⟨n,a⟩ := x
  obtain ⟨l,b⟩ := y
  have n_eq : l=n := by
    calc l = (data ⟨l,b⟩).card := b.out.property.symm
         _ = ((data ⟨l,b⟩).map g.val.toEmbedding).card := (Finset.card_map _).symm
         _ = (data ⟨n,a⟩).card := congrArg Finset.card eq
         _ = n := a.out.property
  subst l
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
  obtain ⟨g,hg⟩ := Quotient.exact eq
  obtain ⟨h,hh⟩ := g.property
  exact ⟨h,by rw [←shape_translate π ρ commute,hh];exact hg⟩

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
  letI := (ordinary ρ K q.out).action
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
    ((Function.Embedding.refl (B ρ)).sigmaMap F)
  refine ⟨code.trans (joinPaint ρ K),?_⟩
  intro x
  change (paint (base π ρ x).out (code x).2.out).wt (fun t=>t.1+1)=x.1
  rw [paint_wt,DecorationGraph.wt_out]
  exact (shape_weight π (data x)).trans x.2.out.property

#print axioms setOrbit_decoration_embedding
end KiwiLean.R418.OccupiedSetPattern
```

## `KiwiLean/R418/FinitePartitionSetSeries.lean`

SHA-256: `5023c9be7d2d1a935e251373b1f65db9337eb71fb2d2d273ee7492c02ddfa587`

```lean
import KiwiLean.R418.Assembly
import KiwiLean.R418.NormalizedOrbitBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! A finite genuine component quotient does not need BBH or a
Burnside comparison. Ordering its finitely many components only costs a
fixed product of local ordinary series. The coding uses actual finite
exterior stabilizers (no global numbering invariance is assumed). -/
namespace KiwiLean.R418
open Finset
open scoped NNReal ENNReal
variable {α β : Type*} [DecidableEq α]

private lemma tsum_coloured_words {Y : Type*} (b : Y→ℝ≥0∞) (q : ℕ) :
    (∑' t : Fin q→Y, ∏ i,b (t i))=(∑'j,b j)^q := by
  induction q with
  | zero => simp [tsum_fintype]
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1)=>Y)
    rw [←e.tsum_eq (fun t => ∏ i,b (t i)),ENNReal.tsum_prod']
    simp only [e,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,ENNReal.tsum_mul_left,ih,ENNReal.tsum_mul_right,pow_succ']

private abbrev SetIn (π : α→β) (i : β) (n : ℕ) := {s : Set.powersetCard α n // ∀z∈s.val,π z=i}
private abbrev LocalTag (K : ℕ→ℕ) := (j : ℕ) × Fin (K j)

/-- An orbit of n-sets over a *fixed finite partition* can be charged
to one ordered list of actual component sizes and local colours. -/
theorem finite_partition_set_series (G : Subgroup (Equiv.Perm α)) {q : ℕ} (π : α→Fin q)
    (oligo : ∀n,Finite (SetOrbits G α n)) (K : ℕ→ℕ)
    (col : ∀(i : Fin q) (j : ℕ),SetIn π i j→Fin (K j))
    (detect : ∀i j s t,col i j s=col i j t → ExteriorSetTypeEq G {x|π x=i} s.val.val t.val.val)
    (z : ℝ≥0) (localSum : Summable (fun j : ℕ=>(K j:ℝ≥0)*z^j)) :
    Summable (fun n : ℕ=>setOrbitSeq G α n*z^n) := by
  classical
  let piece (s : Finset α) (i : Fin q) := s.filter (fun x=>π x=i)
  let part (s : Finset α) (i : Fin q) : SetIn π i (piece s i).card :=
    ⟨⟨piece s i,rfl⟩,fun _ hz=>(mem_filter.mp hz).2⟩
  let O := (n : ℕ) × SetOrbits G α n
  let word (o : O) (i : Fin q) : LocalTag K := ⟨(piece o.2.out.val i).card,col i _ (part o.2.out.val i)⟩
  have weight (o : O) : (∑i,(word o i).1)=o.1 :=
    (card_eq_sum_card_fiberwise (s:=o.2.out.val) (t:=univ) (f:=π) (fun _ _=>mem_univ _)).symm.trans o.2.out.property
  have unpack (i : Fin q) {n k : ℕ} (s : SetIn π i n) (t : SetIn π i k)
      (eq : (⟨n,col i n s⟩ : LocalTag K)=⟨k,col i k t⟩) : ExteriorSetTypeEq G {x |π x=i} s.val.val t.val.val := by
    obtain rfl : n=k := congrArg Sigma.fst eq
    exact detect i n s t (sigma_mk_injective eq)
  have inj : Function.Injective word := by
    rintro ⟨n,o⟩ ⟨k,u⟩ eq
    obtain rfl : n=k := (weight ⟨n,o⟩).symm.trans ((congrArg (fun h : Fin q → LocalTag K => ∑i,(h i).1) eq).trans (weight ⟨k,u⟩))
    have he (i : Fin q) := unpack i (part o.out.val i) (part u.out.val i) (congrFun eq i)
    have dis (i j : Fin q) (ne : i≠j) : Disjoint {x : α |π x=i} {x |π x=j} := Set.disjoint_left.mpr fun _ hi hj=>ne (hi.symm.trans hj)
    obtain ⟨g,hg,move⟩ := assemble_set_types G (fun i=>{x|π x=i}) dis (piece o.out.val) (piece u.out.val)
      (fun i=>(part o.out.val i).property) (fun i=>(part u.out.val i).property) he
    let h : G := ⟨g,hg⟩
    have hu : h • o.out=u.out := by
      apply Subtype.ext
      ext a
      rw [Set.powersetCard.coe_smul,Finset.mem_smul_finset]
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact (mem_filter.mp ((move (π x) (g x)).mp ⟨x,mem_filter.mpr ⟨hx,rfl⟩,rfl⟩)).1
      · intro ha
        obtain ⟨x,hx,eq⟩ := (move (π a) a).mpr (mem_filter.mpr ⟨ha,rfl⟩)
        exact ⟨x,(mem_filter.mp hx).1,eq⟩
    exact congrArg (Sigma.mk n) (o.out_eq.symm.trans ((Quotient.sound ⟨h,hu⟩).symm.trans u.out_eq))
  let b (t : LocalTag K) := (z:ℝ≥0∞)^t.1
  have eval (o : O) : (∏i,b (word o i))=(z:ℝ≥0∞)^o.1 := by
    simp only [b,Finset.prod_pow_eq_pow_sum,weight]
  have base : (∑' t,b t)=∑'j,((K j:ℝ≥0∞)*(z:ℝ≥0∞)^j) := by
    rw [ENNReal.tsum_sigma]
    apply tsum_congr
    intro j
    simp [b,tsum_fintype,nsmul_eq_mul]
  have rearrange : (∑' n : ℕ,((setOrbitSeq G α n*z^n:ℝ≥0):ℝ≥0∞)) = ∑'o : O,(z:ℝ≥0∞)^o.1 := by
    rw [ENNReal.tsum_sigma]
    apply tsum_congr
    intro j
    let : Finite (SetOrbits G α j) := oligo j
    let : Fintype (SetOrbits G α j) := Fintype.ofFinite _
    simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,setOrbitSeq,Nat.card_eq_fintype_card,ENNReal.coe_mul,ENNReal.coe_natCast,ENNReal.coe_pow]
  apply ENNReal.tsum_coe_ne_top_iff_summable.mp
  rw [rearrange]
  have le : (∑' o : O,(z:ℝ≥0∞)^o.1)≤(∑'t,b t)^q := by
    rw [←tsum_coloured_words]
    simpa only [eval] using ENNReal.tsum_comp_le_tsum_of_injective inj (fun t : Fin q→LocalTag K=>∏i,b (t i))
  apply ne_top_of_le_ne_top _ le
  apply ENNReal.pow_ne_top
  rw [base]
  simpa only [ENNReal.coe_mul,ENNReal.coe_pow,ENNReal.coe_natCast] using ENNReal.tsum_coe_ne_top_iff_summable.mpr localSum

#print axioms finite_partition_set_series
end KiwiLean.R418
```

## `KiwiLean/R418/FiniteComponentLimits.lean`

SHA-256: `3b2087aaab722d36109424f1b7ead1125f8507cd3ba95b5c91dca0be9753a044`

```lean
import KiwiLean.R418.FinitePartitionSetSeries
import KiwiLean.R418.LabelledLimitReduction

/-! Both Cameron limits in the genuine finite-component case, without
assuming any BBH or BL statement. This does not cover infinite
component quotients or close the general ranked proposition. -/
namespace KiwiLean.R418
open Filter
open scoped NNReal ENNReal Topology
variable {α : Type*} [Infinite α] [DecidableEq α]

theorem actual_set_liminf_one_le (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (SetOrbits G α n)) : 1≤liminf (rootRate (setOrbitSeq G α)) atTop := by
  calc (1 : ℝ≥0∞) = liminf (fun _ : ℕ=> (1:ℝ≥0∞)) atTop := by simp
       _ ≤ _ := liminf_le_liminf (Eventually.of_forall fun n => by
         let : Finite (SetOrbits G α n) := oligo n
         let p : Fin n ↪ α := Fin.valEmbedding.trans (Infinite.natEmbedding α)
         let : Nonempty (SetOrbits G α n) := ⟨Quotient.mk _ (Set.powersetCard.ofFinEmb n α p)⟩
         change ((1:ℝ≥0):ℝ≥0∞) ≤ _
         apply ENNReal.coe_le_coe.mpr
         apply NNReal.one_le_rpow _ (by positivity)
         exact_mod_cast (Nat.card_pos (α:=SetOrbits G α n)))

theorem local_set_allowance_series (G : Subgroup (Equiv.Perm α)) (z : ℝ≥0) (hz : z<1)
    (small : ((liminf (rootRate (setOrbitSeq G α)) atTop).toNNReal : ℝ)*(z:ℝ)<1) :
    Summable (fun j : ℕ=>((setAllowance G α j+1:ℕ):ℝ≥0)*z^j) := by
  let d : ℝ := (liminf (rootRate (setOrbitSeq G α)) atTop).toNNReal
  let w := d*(z:ℝ)
  have hd : 0≤d := NNReal.coe_nonneg _
  have hw : 0≤w := mul_nonneg hd z.2
  have hw' : ‖w‖<1 := (Real.norm_eq_abs _).trans (abs_of_nonneg hw) ▸ small
  have sg := summable_geometric_of_lt_one hw (show w<1 from small)
  have sn : Summable (fun j : ℕ=>(j:ℝ)*w^j) := by simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hw'
  have sp : Summable (fun j : ℕ=>Real.exp 1*d*((j:ℝ)+1)*w^j) :=
    ((sn.add sg).mul_left (Real.exp 1*d)).congr (fun _=>by ring)
  have geom := summable_geometric_of_lt_one z.2 (show (z:ℝ)<1 from hz)
  apply NNReal.summable_coe.mp
  apply Summable.of_norm_bounded_eventually_nat (sp.add geom)
  filter_upwards [eventually_gt_atTop 0] with j hj
  have ent : 0≤markerEntropy j := by unfold markerEntropy; positivity
  have bound : (setAllowance G α j:ℝ) ≤ Real.exp 1*((j:ℝ)+1)*d^(j+1) := by
    rw [setAllowance,if_neg hj.ne']
    exact (Nat.floor_le (mul_nonneg ent (pow_nonneg hd _))).trans
      (mul_le_mul_of_nonneg_right (marker_entropy_le_exp hj) (pow_nonneg hd _))
  have first : (setAllowance G α j:ℝ)*(z:ℝ)^j ≤ Real.exp 1*d*((j:ℝ)+1)*w^j := by
    calc (setAllowance G α j:ℝ)*(z:ℝ)^j ≤ (Real.exp 1*((j:ℝ)+1)*d^(j+1))*(z:ℝ)^j := mul_le_mul_of_nonneg_right bound (pow_nonneg z.2 _)
         _ = _ := by dsimp only [w]; rw [mul_pow,pow_succ]; ring
  rw [Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg _)]
  simpa only [NNReal.coe_mul,NNReal.coe_pow,NNReal.coe_natCast,Nat.cast_add,Nat.cast_one,add_mul,one_mul,Pi.add_apply] using add_le_add_right first ((z:ℝ)^j)

/-- The actual, unlabelled set-orbit root limit in the finite-component
case, with both singleton estimates and all local/exterior counts
supplied by the genuine growth theorems. -/
theorem unlabelled_limit_of_finitely_many_components (G : Subgroup (Equiv.Perm α))
    [Finite (GenuineComponents G ℚ)] (oligo : ∀n,Finite (TupleOrbits G α n)) :
    Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 (liminf (rootRate (setOrbitSeq G α)) atTop)) := by
  classical
  apply root_rate_limit_of_series
  intro r hr
  let B := liminf (rootRate (setOrbitSeq G α)) atTop
  have finite : B≠⊤ := (hr.trans_le le_top).ne
  have setO (n) : Finite (SetOrbits G α n) := by
    let : Finite (TupleOrbits G α n) := oligo n
    exact set_orbits_finite_of_tuple_orbits n
  have one : 1<r := ENNReal.coe_lt_coe.mp ((actual_set_liminf_one_le G setO).trans_lt hr)
  have lower : B.toNNReal<r := by rwa [←ENNReal.coe_lt_coe,ENNReal.coe_toNNReal finite]
  have small : (B.toNNReal:ℝ)*((r⁻¹:ℝ≥0):ℝ)<1 := by
    rw [NNReal.coe_inv,←div_eq_mul_inv,div_lt_one (show 0<(r:ℝ) from zero_lt_one.trans one)]
    exact_mod_cast lower
  let : Fintype (GenuineComponents G ℚ) := Fintype.ofFinite _
  let e := Fintype.equivFin (GenuineComponents G ℚ)
  let π := e ∘ componentOf G ℚ
  have finiteL := ((labelled_liminf_le_unlabelled_liminf oligo).trans_lt (lt_top_iff_ne_top.mpr finite)).ne
  let H : AssemblySingletonInputs G := ⟨fun I h => finite_labelled_liminf_one_cut G oligo finiteL I h,
    fun I h=>finite_labelled_liminf_endless_trivial G oligo finiteL I h⟩
  let K (j : ℕ) := setAllowance G α j+1
  have chart (i) : {x : α |π x=i}={x : α|componentOf G ℚ x=e.symm i} := Set.ext (fun x => e.apply_eq_iff_eq_symm_apply)
  have palettes (i) (j : ℕ) : ∃col : {s : Set.powersetCard α j // ∀x∈s.val,x∈({x : α|π x=i} : Set α)}→Fin (K j),
      ∀s t,col s=col t → ExteriorSetTypeEq G {x : α|π x=i} s.val.val t.val.val := by
    rw [chart i]
    obtain ⟨col,hc⟩ := genuine_set_colours G H oligo finite (e.symm i) j
    exact ⟨col,fun s t h=>(hc s t).mp h⟩
  choose col correct using palettes
  have series := finite_partition_set_series G π setO K col correct r⁻¹
    (local_set_allowance_series G r⁻¹ (inv_lt_one_of_one_lt₀ one) small)
  simpa only [div_eq_mul_inv,inv_pow] using series

#print axioms unlabelled_limit_of_finitely_many_components
end KiwiLean.R418
```

## `KiwiLean/R418/UnlabelledLimitReduction.lean`

SHA-256: `711e1826a6e46559e938e2c3b41aa579e96571bd1646166c6380ffd8c060bcdf`

```lean
import KiwiLean.R418.FiniteComponentLimits
import KiwiLean.R418.CellularDecorationSeries
import KiwiLean.R418.SetOrbitDecorationEmbedding

/-! The unlabelled Cameron limit conditional on the cited independent
classification of the *countable quotient action*. All summability and
twisting steps concern the real original set orbits. This statement
does not assert that the classification itself is proved here. -/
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
  letI : Finite (SetOrbits G α n) := oligo n
  letI : Fintype (SetOrbits G α n) := Fintype.ofFinite _
  simp [setOrbitSeq,tsum_fintype,Nat.card_eq_fintype_card,nsmul_eq_mul]

/-- BBH/Bodor structure is needed only for a countably infinite genuine
component quotient whose own normalized lower tuple rate is finite
and whose singleton points cannot be ordered by a formula with finitely
many parameters. All three restrictions are deduced from the original
hypotheses, not postulated at the Cameron endpoint. -/
def QuotientCellularClassificationInput (G : Subgroup (Equiv.Perm α)) : Prop :=
  let Q := finiteAgreementClosure (componentAction G ℚ).range
  Infinite (GenuineComponents G ℚ) → (¬∃ (k : ℕ) (a : Fin k→GenuineComponents G ℚ) (U : ℕ→GenuineComponents G ℚ)
        (ψ : (actionLanguage Q).Formula (Fin k ⊕ Bool)), ∀ i j, comparisonAt Q ψ a (U i) (U j) ↔ i<j) →
      (liminf (rootRate (tupleOrbitSeq Q (GenuineComponents G ℚ))) atTop≠⊤) → CellularGenerated Q

/-- Literal unlabelled root limit, with the original unconditional
singleton criteria and the single, external BBH quotient-classification
implication. No local or global numerical orbit bound is hypothesized. -/
theorem unlabelled_limit_from_quotient_classification [Countable α] [Infinite α]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n, Finite (TupleOrbits G α n))
    (classification : QuotientCellularClassificationInput G) :
    Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 (liminf (rootRate (setOrbitSeq G α)) atTop)) := by
  classical
  apply root_rate_limit_of_series
  intro r hr
  let B := liminf (rootRate (setOrbitSeq G α)) atTop
  have finite : B≠⊤ := (hr.trans_le le_top).ne
  have setO (n) : Finite (SetOrbits G α n) := by
    letI : Finite (TupleOrbits G α n) := oligo n
    exact set_orbits_finite_of_tuple_orbits n
  have one : 1<r := ENNReal.coe_lt_coe.mp ((actual_set_liminf_one_le G setO).trans_lt hr)
  have lower : B.toNNReal<r := by rwa [←ENNReal.coe_lt_coe,ENNReal.coe_toNNReal finite]
  have small : (B.toNNReal:ℝ)*((r⁻¹:ℝ≥0):ℝ)<1 := by
    rw [NNReal.coe_inv,←div_eq_mul_inv,div_lt_one (show 0<(r:ℝ) from zero_lt_one.trans one)]
    exact_mod_cast lower
  have finiteL := ((labelled_liminf_le_unlabelled_liminf oligo).trans_lt (lt_top_iff_ne_top.mpr finite)).ne
  let H : AssemblySingletonInputs G := ⟨fun I h=>finite_labelled_liminf_one_cut G oligo finiteL I h,
    fun I h=>finite_labelled_liminf_endless_trivial G oligo finiteL I h⟩
  let π := componentOf G ℚ
  let ρ := componentAction G ℚ
  let Q := finiteAgreementClosure ρ.range
  have contains : ρ.range≤Q := le_finiteAgreementClosure _
  have none : ¬∃ (k : ℕ) (a : Fin k→GenuineComponents G ℚ) (U : ℕ→GenuineComponents G ℚ)
      (ψ : (actionLanguage Q).Formula (Fin k ⊕ Bool)), ∀ i j, comparisonAt Q ψ a (U i) (U j) ↔ i<j := by
    rintro ⟨k,a,U,ψ,sort⟩
    exact finiteL (component_order_implies_liminf_top G oligo Q contains a U ψ sort)
  have qlow : liminf (rootRate (tupleOrbitSeq Q (GenuineComponents G ℚ))) atTop ≤
      liminf (rootRate (tupleOrbitSeq G α)) atTop := by
    apply liminf_le_liminf (Eventually.of_forall ?_)
    intro n
    letI : Finite (TupleOrbits G α n) := oligo n
    apply ENNReal.coe_le_coe.mpr
    apply NNReal.rpow_le_rpow _ (by positivity)
    apply div_le_div_of_nonneg_right _ (zero_le _)
    exact_mod_cast component_orbit_count_le G ℚ Q contains n
  have cellular : CellularGenerated Q := by
    rcases finite_or_infinite (GenuineComponents G ℚ) with f|f
    · letI := f
      exact .finite Q
    · exact classification f none (qlow.trans_lt (lt_top_iff_ne_top.mpr finiteL)).ne
  let K (j : ℕ) := setAllowance G α j+1
  have bound (c) (j : ℕ) : Nonempty (ExteriorSetPalette G (cells π c) j↪Fin (K j)) := by
    obtain ⟨col,hc⟩ := genuine_set_colours G H oligo finite c j
    exact ⟨intrinsicPaletteEmbedding col hc⟩
  have result := partition_set_series_of_cellular G π ρ (fun _ _=>rfl) setO K (fun c j=>(bound c j).some)
    cellular r⁻¹ (inv_lt_one_of_one_lt₀ one) (local_set_allowance_series G r⁻¹ (inv_lt_one_of_one_lt₀ one) small)
  simpa only [div_eq_mul_inv,inv_pow] using result

#print axioms partition_set_series_of_cellular
#print axioms unlabelled_limit_from_quotient_classification
end KiwiLean.R418
```

