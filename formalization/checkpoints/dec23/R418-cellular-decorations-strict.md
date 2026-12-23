# R418: ordinary cellular decoration series and intrinsic transport

Ordinary decoration convergence for the actual generated cellular hierarchy and intrinsic finite-exterior palette and Burnside components. Neither final Cameron limit nor the general twisted comparison on real sets is asserted.

Restore the following exact sources to the displayed module names under `formalization/`, with a trailing newline. Check with Lean 4.35.0 using `-j1 -DwarningAsError=true --error=hasSorry` and the repository mathlib. The induction includes real finite domains, disjoint products, countably many symmetric copies, conjugation, and passage to larger groups. The finite relation upper bound permits multiple tags at one point; it still has a summable ordinary series. The wreath inventory classification uses one genuine ambient support permutation and independent local actions, not a postulated integer partition.

```json
{
  "scope": "Ordinary decoration convergence for the actual generated cellular hierarchy and intrinsic finite-exterior palette and Burnside components. Neither final Cameron limit nor the general twisted comparison on real sets is asserted.",
  "toolchain": "leanprover/lean4:v4.35.0",
  "flags": [
    "-j1",
    "-DwarningAsError=true",
    "--error=hasSorry"
  ],
  "results": [
    {
      "module": "CellularActions",
      "source_sha256": "9493380236e68bb4e09eac6f35ce2af1a50634bc15356af83019f8bcdb0c10d5",
      "object_sha256": "4255a63c5dda7fc9284eaf0a6a5b4d9a190468b221b324dac7cad2f1d85fef46",
      "strict_log": "START=2026-12-23T02:07:20Z\n9493380236e68bb4e09eac6f35ce2af1a50634bc15356af83019f8bcdb0c10d5  KiwiLean/R418/CellularActions.lean\nEXIT=0\nEND=2026-12-23T02:07:21Z\n9493380236e68bb4e09eac6f35ce2af1a50634bc15356af83019f8bcdb0c10d5  KiwiLean/R418/CellularActions.lean\n4255a63c5dda7fc9284eaf0a6a5b4d9a190468b221b324dac7cad2f1d85fef46  .lake/build/lib/lean/KiwiLean/R418/CellularActions.olean\n"
    },
    {
      "module": "WreathOrbitTypes",
      "source_sha256": "9470b816b80ca274bb7910d30ce16431b50b5b348499235c154b090172ee77d7",
      "object_sha256": "9bfd2bccf5d4de7dfffabcf4ecd8f25b9124de32e5292922905b11b98ce07d22",
      "strict_log": "START=2026-12-23T02:07:03Z\n9470b816b80ca274bb7910d30ce16431b50b5b348499235c154b090172ee77d7  KiwiLean/R418/WreathOrbitTypes.lean\n'KiwiLean.R418.actualWreathOrbitEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.ordinary_wreath_match_iff_multiplicities' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.ordinary_wreath_match_iff_inventory' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:07:06Z\n9470b816b80ca274bb7910d30ce16431b50b5b348499235c154b090172ee77d7  KiwiLean/R418/WreathOrbitTypes.lean\n9bfd2bccf5d4de7dfffabcf4ecd8f25b9124de32e5292922905b11b98ce07d22  .lake/build/lib/lean/KiwiLean/R418/WreathOrbitTypes.olean\n"
    },
    {
      "module": "DecorationGraphs",
      "source_sha256": "385d2c4bade0e7e5502543bb7c4c7ad2a6c83c3c41adb20aabbab3ce7e3f21da",
      "object_sha256": "d4ae70cdfc4a3c5a576c7c64d3ce589f85555210294b2c38d3c5d11035afa605",
      "strict_log": "START=2026-12-23T02:07:53Z\n385d2c4bade0e7e5502543bb7c4c7ad2a6c83c3c41adb20aabbab3ce7e3f21da  KiwiLean/R418/DecorationGraphs.lean\n'KiwiLean.R418.DecorationGraph.finite_series' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.DecorationGraph.sum_series' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:07:57Z\n385d2c4bade0e7e5502543bb7c4c7ad2a6c83c3c41adb20aabbab3ce7e3f21da  KiwiLean/R418/DecorationGraphs.lean\nd4ae70cdfc4a3c5a576c7c64d3ce589f85555210294b2c38d3c5d11035afa605  .lake/build/lib/lean/KiwiLean/R418/DecorationGraphs.olean\n"
    },
    {
      "module": "CellularDecorationSeries",
      "source_sha256": "877f21bfc2d55626adfe78ff0951eb0c3a4201383594b15b698786b7b687416f",
      "object_sha256": "977beea514e80f0e06e7d0c15010bf20428514a6e9620ced7cb8ba8ab691e97c",
      "strict_log": "START=2026-12-23T02:08:14Z\n877f21bfc2d55626adfe78ff0951eb0c3a4201383594b15b698786b7b687416f  KiwiLean/R418/CellularDecorationSeries.lean\n'KiwiLean.R418.wreathInventory_prod' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.DecorationGraph.copies_series' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.DecorationGraph.cellular_series' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:08:17Z\n877f21bfc2d55626adfe78ff0951eb0c3a4201383594b15b698786b7b687416f  KiwiLean/R418/CellularDecorationSeries.lean\n977beea514e80f0e06e7d0c15010bf20428514a6e9620ced7cb8ba8ab691e97c  .lake/build/lib/lean/KiwiLean/R418/CellularDecorationSeries.olean\n"
    },
    {
      "module": "InfiniteStabilizerBurnside",
      "source_sha256": "b8a21df9e7baa17d111e385bda8571f8372e0e201caf57152c7b76786883e8c9",
      "object_sha256": "4708e03a1404d9aa14e6ed28d1ad2fa6cd1733db5604e758f5c3618fcd3d3e8e",
      "strict_log": "START=2026-12-23T02:08:19Z\nb8a21df9e7baa17d111e385bda8571f8372e0e201caf57152c7b76786883e8c9  KiwiLean/R418/InfiniteStabilizerBurnside.lean\n'KiwiLean.R418.twisted_orbit_count_le_arbitrary_group' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:08:22Z\nb8a21df9e7baa17d111e385bda8571f8372e0e201caf57152c7b76786883e8c9  KiwiLean/R418/InfiniteStabilizerBurnside.lean\n4708e03a1404d9aa14e6ed28d1ad2fa6cd1733db5604e758f5c3618fcd3d3e8e  .lake/build/lib/lean/KiwiLean/R418/InfiniteStabilizerBurnside.olean\n"
    },
    {
      "module": "ExteriorSetTransport",
      "source_sha256": "93cc31cd743aeb6ce16032f140b4673295b8072e2ccce1d9947a17262366f3fc",
      "object_sha256": "3074aec7a65e995978fe001c00694025c2c40dd7ea84e24c95c5885f6faf3af1",
      "strict_log": "START=2026-12-23T02:08:58Z\n93cc31cd743aeb6ce16032f140b4673295b8072e2ccce1d9947a17262366f3fc  KiwiLean/R418/ExteriorSetTransport.lean\n'KiwiLean.R418.intrinsicPaletteEmbedding' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.transportExteriorPalette' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:09:02Z\n93cc31cd743aeb6ce16032f140b4673295b8072e2ccce1d9947a17262366f3fc  KiwiLean/R418/ExteriorSetTransport.lean\n3074aec7a65e995978fe001c00694025c2c40dd7ea84e24c95c5885f6faf3af1  .lake/build/lib/lean/KiwiLean/R418/ExteriorSetTransport.olean\n"
    }
  ]
}
```

## `KiwiLean/R418/CellularActions.lean`

```lean
import Mathlib.Basic.Finite.Defs
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Basic

/-! The structural operations of the cited oligomorphic-group classification,
in literal permutation-action language. The supergroup constructor here
is stronger than the closed-supergroup version: an orbit upper bound
requires only subgroup inclusion, not topological closedness. -/
namespace KiwiLean.R418
universe u
variable {α β κ : Type*}

/-- The actual permutation realized on the disjoint-union domain when
`G` acts on each individual copy's underlying points. -/
def wreathDomainPermutation {α : Type*} (H : Subgroup (Equiv.Perm α)) (σ : Equiv.Perm κ) (moves : κ→H) : Equiv.Perm (κ×α) where
  toFun z := (σ z.1,(moves z.1).val z.2)
  invFun z := (σ.symm z.1,(moves (σ.symm z.1)).val.symm z.2)
  left_inv z := by rcases z with ⟨i,x⟩; simp
  right_inv z := by rcases z with ⟨i,x⟩; simp


/-- Two independently acting labelled sorts, on their actual disjoint union. -/
def cellularSum (H : Subgroup (Equiv.Perm α)) (K : Subgroup (Equiv.Perm β)) :
    Subgroup (Equiv.Perm (α⊕β)) := (H.prod K).map (Equiv.Perm.sumCongrHom α β)

/-- Unrestricted permutational wreath product on its imprimitive action
on countably infinitely many genuine copies of the input domain. -/
def cellularCopies (H : Subgroup (Equiv.Perm α)) : Subgroup (Equiv.Perm (ℕ×α)) where
  carrier := {g | ∃ (s : Equiv.Perm ℕ) (h : ℕ→H), wreathDomainPermutation H s h=g}
  one_mem' := ⟨1,fun _ => 1,Equiv.ext (fun _ => rfl)⟩
  mul_mem' := by
    rintro a b ⟨s,h,rfl⟩ ⟨t,k,rfl⟩
    exact ⟨s*t,fun i => h (t i)*k i,Equiv.ext (fun _ => rfl)⟩
  inv_mem' := by
    rintro a ⟨s,h,rfl⟩
    exact ⟨s⁻¹,fun i => (h (s.symm i))⁻¹,Equiv.ext (fun _ => rfl)⟩

/-- A finite derivation from ordinary permutation groups on finite
domains. This is a safe upper envelope of the authentic *closed*
group structural class, not an asserted characterization of theories. -/
inductive CellularGenerated : {α : Type u} → Subgroup (Equiv.Perm α) → Prop
  | finite {α : Type u} [Finite α] (H : Subgroup (Equiv.Perm α)) : CellularGenerated H
  | sum {α β : Type u} {H : Subgroup (Equiv.Perm α)} {K : Subgroup (Equiv.Perm β)} :
      CellularGenerated H → CellularGenerated K → CellularGenerated (cellularSum H K)
  | copies {α : Type u} {H : Subgroup (Equiv.Perm α)} : CellularGenerated H → CellularGenerated (cellularCopies H)
  | conjugate {α β : Type u} {H : Subgroup (Equiv.Perm α)} (e : α ≃ β) :
      CellularGenerated H → CellularGenerated (H.map e.permCongrHom.toMonoidHom)
  | supergroup {α : Type u} {H K : Subgroup (Equiv.Perm α)} : H≤K → CellularGenerated H → CellularGenerated K

end KiwiLean.R418
```

## `KiwiLean/R418/WreathOrbitTypes.lean`

```lean
import KiwiLean.R418.WreathSeries
import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finsupp.Basic
import Mathlib.Logic.Equiv.Sum

/-! Actual orbit classification at a symmetric wreath node. A finitely
decorated family of copies has a finite support, with each occupied
copy carrying a nonempty configuration in X. Matching means one actual
permutation of the copy indices and an actual, independently specified
group element on every copy. Orbit multiplicities classify these
objects. In particular no inconsistent canonical numbering of local
representatives is assumed. -/
namespace KiwiLean.R418
open Finset MulAction
variable {κ X G : Type*} [Group G] [MulAction G X]

structure OccupiedCopies (κ X : Type*) where
  support : Finset κ
  decorations : support → X

def OrdinaryWreathMatch (G : Type*) [Group G] [MulAction G X] (a b : OccupiedCopies κ X) : Prop :=
  ∃ (σ : Equiv.Perm κ) (support : ∀j,j∈a.support ↔ σ j∈b.support) (moves : κ→G),
    ∀i : a.support, moves i.val • a.decorations i = b.decorations ⟨σ i.val,(support i.val).mp i.property⟩

def copyOrbitLabel (G : Type*) [Group G] [MulAction G X] (a : OccupiedCopies κ X) (i : a.support) : orbitRel.Quotient G X :=
  Quotient.mk _ (a.decorations i)

noncomputable def copyMultiplicity (G : Type*) [Group G] [MulAction G X] (a : OccupiedCopies κ X) (t : orbitRel.Quotient G X) : ℕ :=
  Nat.card {i : a.support // copyOrbitLabel G a i=t}

/-- Equality of multiplicities gives a bijection of *actual* occupied
indices preserving their local orbit. This does not require the index
set or the set of possible decorations to be countable. -/
private noncomputable def occupiedEquiv (a b : OccupiedCopies κ X)
    (eq : ∀t,copyMultiplicity G a t=copyMultiplicity G b t) :
    {e : a.support ≃ b.support // ∀i,copyOrbitLabel G a i=copyOrbitLabel G b (e i)} := by
  classical
  let E (t : orbitRel.Quotient G X) : {i : a.support // copyOrbitLabel G a i=t} ≃ {j : b.support // copyOrbitLabel G b j=t} :=
    Fintype.equivOfCardEq (by simpa only [copyMultiplicity,Nat.card_eq_fintype_card] using eq t)
  let e := (Equiv.sigmaFiberEquiv (copyOrbitLabel G a)).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv (copyOrbitLabel G b)))
  exact ⟨e,fun i=>(E _ ⟨i,rfl⟩).property.symm⟩

/-- Genuine (possibly overlapping) supports may be matched by an
ambient permutation. Recover the local group moves only after aligning
these supports; extensions outside the occupied copies can be identity. -/
theorem ordinary_wreath_match_iff_multiplicities (a b : OccupiedCopies κ X) :
    OrdinaryWreathMatch G a b ↔ ∀t,copyMultiplicity G a t=copyMultiplicity G b t := by
  classical
  constructor
  · rintro ⟨σ,hs,moves,aligned⟩ t
    let e := σ.subtypeEquiv hs
    have same (i : a.support) : copyOrbitLabel G a i=copyOrbitLabel G b (e i) := by
      symm
      apply Quotient.sound
      exact ⟨moves i.val,aligned i⟩
    exact Nat.card_congr (e.subtypeEquiv fun i => (same i) ▸ Iff.rfl)
  · intro eq
    let e := (occupiedEquiv a b eq).val
    have same : ∀i,copyOrbitLabel G a i=copyOrbitLabel G b (e i) := (occupiedEquiv a b eq).property
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (fun i : a.support=>i.val) (fun i : a.support=>(e i).val)
      Subtype.val_injective (Subtype.val_injective.comp e.injective)
    have hs (j : κ) : j∈a.support ↔ σ j∈b.support := by
      constructor
      · intro hj
        rw [show σ j=(e ⟨j,hj⟩).val from hσ ⟨j,hj⟩]
        exact (e ⟨j,hj⟩).property
      · intro hj
        let w := e.symm ⟨σ j,hj⟩
        have hit : σ w.val=σ j := (hσ w).trans (congrArg Subtype.val (e.apply_symm_apply _))
        exact σ.injective hit ▸ w.property
    choose g hg using fun i : a.support => Quotient.exact (same i).symm
    let moves (j : κ) : G := if hj : j∈a.support then g ⟨j,hj⟩ else 1
    refine ⟨σ,hs,moves,?_⟩
    intro i
    have target : e i=⟨σ i.val,(hs i.val).mp i.property⟩ := Subtype.ext (hσ i).symm
    simpa only [moves,dite_eq_left i.property,Subtype.coe_eta,target] using hg i

/-- The multiset code is finitely supported, even when there are
infinitely many distinct local decoration weights and orbit types. -/
noncomputable def wreathOrbitInventory (G : Type*) [Group G] [MulAction G X] (a : OccupiedCopies κ X) :
    orbitRel.Quotient G X →₀ ℕ := by
  classical
  refine Finsupp.onFinset (univ.image (copyOrbitLabel G a)) (copyMultiplicity G a) ?_
  intro t nz
  by_contra absent
  let : IsEmpty {i : a.support // copyOrbitLabel G a i=t} := ⟨fun i=>absent (i.property ▸ mem_image_of_mem _ (mem_univ i.val))⟩
  exact nz (Nat.card_of_isEmpty)

theorem ordinary_wreath_match_iff_inventory (a b : OccupiedCopies κ X) :
    OrdinaryWreathMatch G a b ↔ wreathOrbitInventory G a = wreathOrbitInventory G b := by
  rw [ordinary_wreath_match_iff_multiplicities]
  exact ⟨fun h=>Finsupp.ext h,fun h i=>DFunLike.congr_fun h i⟩

/-- The true wreath transport relation is a setoid because its two
coordinates are realized by actual permutations, as witnessed above. -/
def wreathBankSetoid (G κ X : Type*) [Group G] [MulAction G X] : Setoid (OccupiedCopies κ X) where
  r := OrdinaryWreathMatch G
  iseqv := ⟨fun a => (ordinary_wreath_match_iff_inventory a a).mpr rfl,
    fun {a b} h=>(ordinary_wreath_match_iff_inventory b a).mpr ((ordinary_wreath_match_iff_inventory a b).mp h).symm,
    fun {a b c} h k=>(ordinary_wreath_match_iff_inventory a c).mpr (((ordinary_wreath_match_iff_inventory a b).mp h).trans ((ordinary_wreath_match_iff_inventory b c).mp k))⟩

/-- Every finite multiplicity vector of *actual base orbits* is
realized on an infinite set of copies. No choice of labellings needs to
be equivariant, and both sides include the empty bank. -/
theorem wreathInventory_surjective [Infinite κ] : Function.Surjective (wreathOrbitInventory G (κ:=κ) (X:=X)) := by
  classical
  intro h
  let Q := orbitRel.Quotient G X
  let S := (r : h.support) × Fin (h r.val)
  let p : S ↪ κ := (Fintype.equivFin S).toEmbedding.trans (Fin.valEmbedding.trans (Infinite.natEmbedding κ))
  let E := univ.map p
  let slot (s : S) : E := ⟨p s,mem_map_of_mem p (mem_univ s)⟩
  let e : S ≃ E := Equiv.ofBijective slot ⟨fun _ _ eq=>p.injective (congrArg Subtype.val eq),by
    intro j
    obtain ⟨r,_,eq⟩ := mem_map.mp j.property
    exact ⟨r,Subtype.ext eq⟩⟩
  let B : OccupiedCopies κ X := ⟨E,fun i=>(e.symm i).1.val.out⟩
  refine ⟨B,Finsupp.ext (fun t=>?_)⟩
  have eval (i : S) : copyOrbitLabel G B (e i)=i.1.val := by
    change Quotient.mk _ (e.symm (e i)).1.val.out=i.1.val
    rw [e.symm_apply_apply,Quotient.out_eq]
  let filt := {i : S // i.1.val=t}
  let E₁ : filt ≃ {j : B.support // copyOrbitLabel G B j=t} := e.subtypeEquiv (fun i=>by rw [eval])
  let E₂ : filt ≃ Fin (h t) := {
    toFun := fun i=>Fin.cast (congrArg (fun r : Q=>h r) i.property) i.val.2
    invFun := fun j=>⟨⟨⟨t,Finsupp.mem_support_iff.mpr (by have := j.isLt; omega)⟩,j⟩,rfl⟩
    left_inv := by rintro ⟨⟨⟨r,hr⟩,j⟩,eq⟩; change r=t at eq; subst t; rfl
    right_inv := fun _=>rfl }
  exact (Nat.card_congr (E₁.symm.trans E₂)).trans (Nat.card_fin _)

/-- Standard multiset inventory theorem *on genuine copy transports*. -/
noncomputable def actualWreathOrbitEquiv [Infinite κ] :
    Quotient (wreathBankSetoid G κ X) ≃ (orbitRel.Quotient G X →₀ ℕ) := by
  let I : Quotient (wreathBankSetoid G κ X) → (orbitRel.Quotient G X →₀ ℕ) := Quotient.lift (wreathOrbitInventory G (κ:=κ) (X:=X)) (fun a b h=>(ordinary_wreath_match_iff_inventory a b).mp h)
  apply Equiv.ofBijective I
  constructor
  · intro x y he
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b => exact Quotient.sound ((ordinary_wreath_match_iff_inventory a b).mpr he)
  · intro t
    obtain ⟨a,ha⟩ := wreathInventory_surjective (G:=G) (κ:=κ) (X:=X) t
    exact ⟨Quotient.mk _ a,ha⟩

#print axioms actualWreathOrbitEquiv
#print axioms ordinary_wreath_match_iff_multiplicities
#print axioms ordinary_wreath_match_iff_inventory
end KiwiLean.R418
```

## `KiwiLean/R418/DecorationGraphs.lean`

```lean
import KiwiLean.R418.CellularActions
import KiwiLean.R418.WreathSeries
import Mathlib.Data.Finset.Preimage
import Mathlib.GroupTheory.GroupAction.Quotient

/-! Ordinary coloured finite relations. A genuine ordinary decoration is
the graph of a partial function; we allow all finite binary relations
as an upper bound. This enlarges each orbit series but **does not**
identify distinct true decorations, as all transports act only on the
first coordinate. Positive weights make this relaxed class summable
under exactly the same finite/product/wreath induction. -/
namespace KiwiLean.R418
open Finset MulAction
variable {α β κ T : Type*}

@[ext] structure DecorationGraph (α T : Type*) where
  graph : Finset (α × T)

namespace DecorationGraph
def change (e : α ≃ β) (a : DecorationGraph α T) : DecorationGraph β T :=
  ⟨a.graph.map (e.prodCongr (Equiv.refl T)).toEmbedding⟩

@[simp] theorem mem_change (e : α ≃ β) (a : DecorationGraph α T) (x : α) (t : T) :
    (e x,t)∈(a.change e).graph ↔ (x,t)∈a.graph :=
  mem_map' (e.prodCongr (Equiv.refl T)).toEmbedding (a:=(x,t)) (s:=a.graph)

theorem change_ext (e : α ≃ β) (a : DecorationGraph α T) (b : DecorationGraph β T) :
    a.change e=b ↔ ∀x t,(x,t)∈a.graph ↔ (e x,t)∈b.graph := by
  constructor
  · rintro rfl x t; exact (mem_change _ _ _ _).symm
  · intro h
    apply DecorationGraph.ext
    ext p
    obtain ⟨y,t⟩ := p
    obtain ⟨x,rfl⟩ := e.surjective y
    exact (mem_change _ _ _ _).trans (h x t)

instance (H : Subgroup (Equiv.Perm α)) : MulAction H (DecorationGraph α T) where
  smul g a := a.change g.val
  one_smul a := (change_ext _ a a).mpr (fun _ _=>Iff.rfl)
  mul_smul g h a := (change_ext _ _ _).mpr (fun x t => ((mem_change g.val (a.change h.val) (h.val x) t).trans (mem_change h.val a x t)).symm)

def wt (w : T→ℕ) (a : DecorationGraph α T) := ∑p∈a.graph,w p.2
@[simp] theorem wt_change (w : T→ℕ) (e : α ≃ β) (a : DecorationGraph α T) :
    (a.change e).wt w=a.wt w := by simp [wt,change]

abbrev Orbits (H : Subgroup (Equiv.Perm α)) (T : Type*) :=
  orbitRel.Quotient H (DecorationGraph α T)

def orbitWt (H : Subgroup (Equiv.Perm α)) (w : T→ℕ) : Orbits H T→ℕ :=
  Quotient.lift (wt w) (by intro a b he; obtain ⟨g,hg⟩ := he; rw [←hg]; exact wt_change w g.val b)

theorem eq_of_out_smul {H : Subgroup (Equiv.Perm α)} {a b : Orbits H T}
    (g : H) (h : g • b.out=a.out) : a=b := by
  calc a = Quotient.mk _ a.out := a.out_eq.symm
       _ = Quotient.mk _ b.out := Quotient.sound ⟨g,h⟩
       _ = b := b.out_eq

def Series (H : Subgroup (Equiv.Perm α)) (w : T→ℕ) (z : ℝ) :=
  Summable (fun o : Orbits H T => z^(orbitWt H w o))

theorem wt_out (H : Subgroup (Equiv.Perm α)) (w : T→ℕ) (o : Orbits H T) :
    o.out.wt w=orbitWt H w o := congrArg (orbitWt H w) o.out_eq

theorem finite_series [Finite α] (H : Subgroup (Equiv.Perm α)) (w : T→ℕ) {z : ℝ}
    (hz : 0≤z) (base : Summable (fun t=>z^(w t))) : Series H w z := by
  classical
  have one : Summable (fun _ : α=>(1:ℝ)) := Summable.of_finite
  have allsub : Summable (fun p : α×T=>z^(w p.2)) := by
    simpa only [one_mul] using one.mul_of_nonneg base (fun _=>zero_le_one) (fun _=>pow_nonneg hz _)
  let code (o : Orbits H T) := o.out.graph
  have inj : Function.Injective code := fun a b eq => a.out_eq.symm.trans
    ((congrArg (Quotient.mk _) (DecorationGraph.ext eq)).trans b.out_eq)
  exact ((summable_finsetProd_of_summable_nonneg (fun _=>pow_nonneg hz _) allsub).comp_injective inj).congr
    (fun o=>by
      change (∏p∈o.out.graph,z^(w p.2))=_
      rw [Finset.prod_pow_eq_pow_sum]
      exact congrArg (z^·) (wt_out H w o))

/-- Taking a larger group only makes orbits coarser; the natural
choice of one old orbit in each new orbit preserves the exact weight. -/
theorem super_series {H K : Subgroup (Equiv.Perm α)} (le : H≤K) (w : T→ℕ) (z : ℝ)
    (small : Series H w z) : Series K w z := by
  let code (a : Orbits K T) : Orbits H T := Quotient.mk _ a.out
  have inj : Function.Injective code := by
    intro a b he
    obtain ⟨g,hg⟩ := Quotient.exact he
    exact eq_of_out_smul (⟨g.val,le g.property⟩:K) hg
  exact (small.comp_injective inj).congr (fun o=>congrArg (z^·) (wt_out _ w o))

theorem conjugate_series (H : Subgroup (Equiv.Perm α)) (e : α≃β) (w : T→ℕ) (z : ℝ)
    (small : Series H w z) : Series (H.map e.permCongrHom.toMonoidHom) w z := by
  let K := H.map e.permCongrHom.toMonoidHom
  let code (a : Orbits K T) : Orbits H T := Quotient.mk _ (a.out.change e.symm)
  have inj : Function.Injective code := by
    intro a b he
    obtain ⟨h,hh⟩ := Quotient.exact he
    let g : K := ⟨e.permCongr h.val,⟨h.val,h.property,rfl⟩⟩
    change (b.out.change e.symm).change h.val=a.out.change e.symm at hh
    have move := (change_ext h.val _ _).mp hh
    have H' : g • b.out=a.out := by
      apply (change_ext g.val _ _).mpr
      intro y t
      obtain ⟨x,rfl⟩ := e.surjective y
      calc (e x,t)∈b.out.graph ↔ (x,t)∈(b.out.change e.symm).graph := by simpa using (mem_change e.symm b.out (e x) t).symm
           _ ↔ (h.val x,t)∈(a.out.change e.symm).graph := move x t
           _ ↔ (e (h.val x),t)∈a.out.graph := by simpa using mem_change e.symm a.out (e (h.val x)) t
           _ ↔ _ := by simp [g,Equiv.permCongr_apply]
    exact eq_of_out_smul g H'
  exact (small.comp_injective inj).congr (fun o=>congrArg (z^·) ((wt_change w e.symm o.out).trans (wt_out _ w o)))

noncomputable def slice (e : α ↪ β) (a : DecorationGraph β T) : DecorationGraph α T :=
  ⟨a.graph.preimage ((e.prodMap (Function.Embedding.refl T)) : α×T→β×T)
    (e.prodMap (Function.Embedding.refl T)).injective.injOn⟩

@[simp] theorem mem_slice (e : α ↪ β) (a : DecorationGraph β T) (x : α) (t : T) :
    (x,t)∈(a.slice e).graph ↔ (e x,t)∈a.graph := Finset.mem_preimage (hf:=(e.prodMap (Function.Embedding.refl T)).injective.injOn)

open Classical in
theorem wt_slice_filter (e : α ↪ β) (a : DecorationGraph β T) (w : T→ℕ) :
    (a.slice e).wt w = ∑p∈a.graph with p.1∈Set.range e,w p.2 := by
  classical
  let f := e.prodMap (Function.Embedding.refl T)
  have eq : (a.slice e).graph.map f=a.graph.filter (fun p=>p.1∈Set.range e) := by
    ext p
    obtain ⟨y,t⟩ := p
    constructor
    · rintro h
      obtain ⟨⟨x,j⟩,hx,he⟩ := mem_map.mp h
      change (e x,j)=(y,t) at he
      cases he
      exact mem_filter.mpr ⟨(mem_slice _ _ _ _).mp hx,⟨x,rfl⟩⟩
    · intro h
      obtain ⟨ht,⟨x,rfl⟩⟩ := mem_filter.mp h
      exact mem_map.mpr ⟨(x,t),(mem_slice _ _ _ _).mpr ht,rfl⟩
  rw [←eq,sum_map]
  rfl

theorem sum_series (H : Subgroup (Equiv.Perm α)) (K : Subgroup (Equiv.Perm β))
    (w : T→ℕ) {z : ℝ} (hz : 0≤z) (ha : Series H w z) (hb : Series K w z) :
    Series (cellularSum H K) w z := by
  classical
  let J := cellularSum H K
  let left (a : DecorationGraph (α⊕β) T) := a.slice (Function.Embedding.inl : α ↪ α⊕β)
  let right (a : DecorationGraph (α⊕β) T) := a.slice (Function.Embedding.inr : β ↪ α⊕β)
  let code (o : Orbits J T) : Orbits H T × Orbits K T := (Quotient.mk _ (left o.out),Quotient.mk _ (right o.out))
  have split (a : DecorationGraph (α⊕β) T) : (left a).wt w+(right a).wt w=a.wt w := by
    rw [show (left a).wt w=_ from wt_slice_filter _ a w,show (right a).wt w=_ from wt_slice_filter _ a w]
    have comp (p : (α⊕β)×T) :
        (p.1∈Set.range (Function.Embedding.inr : β↪α⊕β)) ↔ p.1∉Set.range (Function.Embedding.inl : α↪α⊕β) := by
      rcases p with ⟨a|b,t⟩ <;> simp
    simpa only [wt,comp] using (sum_filter_add_sum_filter_not a.graph
      (fun p=>p.1∈Set.range (Function.Embedding.inl : α↪α⊕β)) (fun p=>w p.2))
  have inj : Function.Injective code := by
    intro a b eq
    obtain ⟨h,hh⟩ := Quotient.exact (congrArg Prod.fst eq)
    obtain ⟨k,hk⟩ := Quotient.exact (congrArg Prod.snd eq)
    let g : J := ⟨Equiv.sumCongr h.val k.val,⟨(h.val,k.val),⟨h.property,k.property⟩,rfl⟩⟩
    have move : g • b.out=a.out := by
      apply (change_ext g.val _ _).mpr
      rintro (x|y) t
      · exact (mem_slice _ _ _ _).symm.trans (((change_ext h.val _ _).mp hh x t).trans (mem_slice _ _ _ _))
      · exact (mem_slice _ _ _ _).symm.trans (((change_ext k.val _ _).mp hk y t).trans (mem_slice _ _ _ _))
    exact eq_of_out_smul g move
  exact ((ha.mul_of_nonneg hb (fun _=>pow_nonneg hz _) (fun _=>pow_nonneg hz _)).comp_injective inj).congr
    (fun o=>by change z^((left o.out).wt w)*z^((right o.out).wt w)=_; rw [←pow_add,split,wt_out])

end DecorationGraph
#print axioms DecorationGraph.finite_series
#print axioms DecorationGraph.sum_series
end KiwiLean.R418
```

## `KiwiLean/R418/CellularDecorationSeries.lean`

```lean
import KiwiLean.R418.DecorationGraphs
import KiwiLean.R418.WreathOrbitTypes
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! Ordinary decoration series throughout the actual generated cellular
class. The copy step recovers independently acting copies and one real
permutation of the copy indices, not just a numerical Euler product. -/
namespace KiwiLean.R418
open Finset MulAction
variable {α β κ X T G : Type*} [Group G] [MulAction G X]

theorem wreathInventory_prod (a : OccupiedCopies κ X)
    (b : orbitRel.Quotient G X→ℝ) :
    (wreathOrbitInventory G a).prod (fun t k=>b t^k)=∏i : a.support,b (copyOrbitLabel G a i) := by
  classical
  let L := copyOrbitLabel G a
  let S := univ.image L
  have within : (wreathOrbitInventory G a).support⊆S := Finsupp.support_onFinset_subset
  rw [Finsupp.prod_of_support_subset _ within _ (fun _ _=>pow_zero _)]
  have row (t : orbitRel.Quotient G X) :
      b t ^ (wreathOrbitInventory G a t) = ∏i∈univ.filter (fun i=>L i=t),b (L i) := by
    have card : (wreathOrbitInventory G a t)=(univ.filter (fun i=>L i=t)).card := by
      change Nat.card {i : a.support // L i=t}=_
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_of_subtype _ (fun i=>by simp)
    rw [card,←prod_const]
    apply prod_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  simp_rw [row]
  exact prod_fiberwise_of_maps_to (s:=univ) (t:=S) (g:=L) (fun i hi=>mem_image_of_mem L hi) fun i=>b (L i)

namespace DecorationGraph
abbrev Positive (α T : Type*) := {a : DecorationGraph α T // a.graph.Nonempty}

instance positiveAction (H : Subgroup (Equiv.Perm α)) : MulAction H (Positive α T) where
  smul g a := ⟨g • a.val,by obtain ⟨⟨x,t⟩,hx⟩ := a.property; exact ⟨(g.val x,t),(mem_change _ _ _ _).mpr hx⟩⟩
  one_smul a := Subtype.ext (one_smul _ a.val)
  mul_smul g h a := Subtype.ext (mul_smul g h a.val)

def copyAt (i : κ) : α ↪ κ×α :=
  ⟨fun x=>(i,x),fun _ _ h=>congrArg Prod.snd h⟩

noncomputable def occupied (a : DecorationGraph (κ×α) T) : Finset κ := by
  classical exact a.graph.image (fun p=>p.1.1)

theorem mem_occupied_iff (a : DecorationGraph (κ×α) T) (i : κ) :
    i∈a.occupied ↔ ∃x t,((i,x),t)∈a.graph := by
  classical
  constructor
  · intro h
    obtain ⟨⟨⟨j,x⟩,t⟩,hh,eq⟩ := mem_image.mp h
    subst i
    exact ⟨x,t,hh⟩
  · rintro ⟨x,t,h⟩
    exact mem_image_of_mem _ h

noncomputable def bank (a : DecorationGraph (κ×α) T) : OccupiedCopies κ (Positive α T) :=
  ⟨a.occupied,fun i=>⟨a.slice (copyAt i.val),by
    obtain ⟨x,t,h⟩ := (mem_occupied_iff _ _).mp i.property
    exact ⟨(x,t),(mem_slice _ _ _ _).mpr h⟩⟩⟩

theorem bank_wt (a : DecorationGraph (κ×α) T) (w : T→ℕ) :
    (∑i : a.occupied,((a.bank.decorations i).val.wt w))=a.wt w := by
  classical
  have row (i : κ) : (a.slice (copyAt i)).wt w=∑p∈a.graph with p.1.1=i,w p.2 := by
    rw [wt_slice_filter]
    have iff (p : (κ×α)×T) : p.1∈Set.range (copyAt i) ↔ p.1.1=i := by
      rcases p with ⟨⟨j,x⟩,t⟩
      exact ⟨fun ⟨_,h⟩=>(congrArg Prod.fst h).symm,fun h=>⟨x,by change j=i at h; subst j; rfl⟩⟩
    simp only [iff]
  change (∑i : a.occupied,(a.slice (copyAt i.val)).wt w)=_
  rw [Finset.sum_coe_sort (s:=a.occupied) (f:=fun i=>(a.slice (copyAt i)).wt w)]
  simp_rw [row]
  exact sum_fiberwise_of_maps_to (s:=a.graph) (t:=a.occupied) (g:=fun p=>p.1.1)
    (fun p hp=>mem_image_of_mem _ hp) (fun p=>w p.2)

private def positiveToOrbit (H : Subgroup (Equiv.Perm α)) :
    orbitRel.Quotient H (Positive α T)→Orbits H T :=
  Quotient.map Subtype.val (by intro a b h; obtain ⟨g,hg⟩ := h; exact ⟨g,congrArg Subtype.val hg⟩)

private theorem positiveToOrbit_injective (H : Subgroup (Equiv.Perm α)) :
    Function.Injective (positiveToOrbit (T:=T) H) := by
  intro a b he
  induction a using Quotient.inductionOn with
  | _ x =>
    induction b using Quotient.inductionOn with
    | _ y =>
      obtain ⟨g,hg⟩ := Quotient.exact he
      exact Quotient.sound ⟨g,Subtype.ext hg⟩

theorem copies_series (H : Subgroup (Equiv.Perm α)) (w : T→ℕ) (pos : ∀t,0<w t)
    {z : ℝ} (hz : 0≤z) (hz1 : z<1) (small : Series H w z) :
    Series (cellularCopies H) w z := by
  classical
  let P := orbitRel.Quotient H (Positive α T)
  let d (q : P) := orbitWt H w (positiveToOrbit H q)
  let b (q : P) := z^(d q)
  have bd (q : P) : 0<d q := by
    induction q using Quotient.inductionOn with
    | _ a =>
      obtain ⟨x,hx⟩ := a.property
      exact Finset.sum_pos' (f:=fun p : α×T=>w p.2) (fun _ _=>Nat.zero_le _) ⟨x,hx,pos x.2⟩
  have cap (q : P) : b q≤z := by
    calc b q ≤ z^1 := pow_le_pow_of_le_one hz hz1.le (bd q)
         _ = _ := pow_one _
  have sumb : Summable b := small.comp_injective (positiveToOrbit_injective H)
  have bankSeries := multiset_weight_summable hz hz1 (fun i=>pow_nonneg hz (d i)) cap sumb
  let J := cellularCopies H
  let code (o : Orbits J T) := wreathOrbitInventory H o.out.bank
  have inj : Function.Injective code := by
    intro a b he
    obtain ⟨s,hs,moves,aligned⟩ := (ordinary_wreath_match_iff_inventory (G:=H) b.out.bank a.out.bank).mpr he.symm
    let g : J := ⟨wreathDomainPermutation H s moves,⟨s,moves,rfl⟩⟩
    have move : g • b.out=a.out := by
      apply (change_ext g.val _ _).mpr
      rintro ⟨i,x⟩ t
      by_cases hi : i∈b.out.occupied
      · have m := congrArg Subtype.val (aligned ⟨i,hi⟩)
        exact (mem_slice _ _ _ _).symm.trans (((change_ext (moves i).val _ _).mp m x t).trans (mem_slice _ _ _ _))
      · have empty := not_iff_not.mpr (hs i)
        exact ⟨fun h=>False.elim (hi ((mem_occupied_iff _ _).mpr ⟨x,t,h⟩)),
          fun h=>False.elim ((empty.mp hi) ((mem_occupied_iff _ _).mpr ⟨(moves i).val x,t,h⟩))⟩
    exact eq_of_out_smul g move
  refine (bankSeries.comp_injective inj).congr (fun o=>?_)
  change (wreathOrbitInventory H o.out.bank).prod (fun t k=>b t^k)=_
  rw [wreathInventory_prod]
  change (∏i : o.out.occupied,z^((o.out.bank.decorations i).val.wt w))=_
  rw [prod_pow_eq_pow_sum,bank_wt,wt_out]

/-- Every *actual* finite derivation from finite domains by disjoint
products, unrestricted countable symmetric copies, conjugation and
supergroups preserves ordinary summability. This is the entire analytic
content of §8 after the quoted structural classification. -/
theorem cellular_series {H : Subgroup (Equiv.Perm α)} (C : CellularGenerated H)
    (w : T→ℕ) (pos : ∀t,0<w t) {z : ℝ} (hz : 0≤z) (hz1 : z<1)
    (base : Summable (fun t=>z^(w t))) : Series H w z := by
  induction C with
  | finite K => exact finite_series K w hz base
  | sum _ _ a b => exact sum_series _ _ w hz a b
  | copies _ a => exact copies_series _ w pos hz hz1 a
  | conjugate e _ a => exact conjugate_series _ e w z a
  | supergroup le _ a => exact super_series le w z a

end DecorationGraph
#print axioms wreathInventory_prod
#print axioms DecorationGraph.copies_series
#print axioms DecorationGraph.cellular_series
end KiwiLean.R418
```

## `KiwiLean/R418/InfiniteStabilizerBurnside.lean`

```lean
import KiwiLean.R418.TwistedBurnside
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Group.Prod

/-! Passing from the actual (generally infinite) setwise stabilizer to
one finite image on positions, local decorations and ordinary colours
simultaneously. The same group is averaged for both actions: independently
choosing two finite quotient groups would not justify termwise Burnside. -/
namespace KiwiLean.R418
open Equiv MulAction

/-- Factor an action by any surjective homomorphism preserving the
actual permutations. All orbit relations, not merely their counts, agree. -/
theorem orbitRel_surjective_factor {G H : Type*} [Group G] [Group H] (X : Type*)
    [MulAction G X] [MulAction H X] (π : G→*H) (onto : Function.Surjective π)
    (commute : ∀(g:G) (x:X),(π g) • x=g • x) : orbitRel H X=orbitRel G X := by
  apply Setoid.ext
  intro x y
  constructor
  · rintro ⟨h,hh⟩
    obtain ⟨g,rfl⟩ := onto h
    exact ⟨g,(commute _ _).symm.trans hh⟩
  · rintro ⟨g,hg⟩
    exact ⟨π g,(commute _ _).trans hg⟩

/-- Infinite group version of the twisted comparison, with no bound
on the original stabilizer and no passage to its individual cycle
images as separate groups. -/
theorem twisted_orbit_count_le_arbitrary_group {ι G : Type*} [Finite ι] [Group G]
    (σ : G→*Perm ι) (P : ι→Type*) [∀i,Finite (P i)] (c : ι→ℕ) (emb : ∀i,P i↪Fin (c i))
    [MulAction G (∀i,P i)] [MulAction G (∀i,Fin (c i))]
    (hc : ∀g i,c (σ g i)=c i)
    (htr : ∀g i,∃ τ : P i→P (σ g i), ∀x : (∀i,P i),(g • x) (σ g i)=τ (x i))
    (hord : ∀g (x : ∀i,Fin (c i)) i,((g • x) (σ g i)).val=(x i).val) :
    Nat.card (orbitRel.Quotient G (∀i,P i))≤Nat.card (orbitRel.Quotient G (∀i,Fin (c i))) := by
  classical
  let X := (i:ι)→P i
  let Y := (i:ι)→Fin (c i)
  let join : G→*Perm ι × (Perm X × Perm Y) := σ.prod ((toPermHom G X).prod (toPermHom G Y))
  let H := join.range
  let sx : H →* Perm X := (MonoidHom.fst _ _).comp ((MonoidHom.snd _ _).comp join.range.subtype)
  let sy : H →* Perm Y := (MonoidHom.snd _ _).comp ((MonoidHom.snd _ _).comp join.range.subtype)
  let : MulAction H X := MulAction.compHom X sx
  let : MulAction H Y := MulAction.compHom Y sy
  let pv (h : H) := h.val.1
  have mx (g : G) (x : X) : join.rangeRestrict g • x=g • x := rfl
  have my (g : G) (y : Y) : join.rangeRestrict g • y=g • y := rfl
  have relX := orbitRel_surjective_factor X join.rangeRestrict join.rangeRestrict_surjective mx
  have relY := orbitRel_surjective_factor Y join.rangeRestrict join.rangeRestrict_surjective my
  have bound : Nat.card (orbitRel.Quotient H X)≤Nat.card (orbitRel.Quotient H Y) := by
    apply twisted_orbit_count_le (G:=H) pv P c emb
    · intro h i; obtain ⟨g,rfl⟩ := join.rangeRestrict_surjective h; exact hc g i
    · intro h i; obtain ⟨g,rfl⟩ := join.rangeRestrict_surjective h
      obtain ⟨τ,hτ⟩ := htr g i
      exact ⟨τ,fun x=>hτ x⟩
    · intro h y i; obtain ⟨g,rfl⟩ := join.rangeRestrict_surjective h; exact hord g y i
  exact (congrArg (fun r : Setoid X=>Nat.card (Quotient r)) relX) ▸ (congrArg (fun r : Setoid Y=>Nat.card (Quotient r)) relY) ▸ bound

#print axioms twisted_orbit_count_le_arbitrary_group
end KiwiLean.R418
```

## `KiwiLean/R418/ExteriorSetTransport.lean`

```lean
import KiwiLean.R418.ComponentPalette

/-! True local unordered types and their transports under ambient
automorphisms. Numberings of the finite palettes are *not* supposed
equivariant; it is the quotient of the finite-exterior matching relation
itself that moves from one component to the next. -/
namespace KiwiLean.R418
open Finset
variable {α : Type*} {G : Subgroup (Equiv.Perm α)}

abbrev LocalSets (C : Set α) (m : ℕ) := {s : Set.powersetCard α m // ∀x∈s.val,x∈C}

lemma exterior_set_eq_map {C : Set α} {s t : Finset α} : ExteriorSetTypeEq G C s t ↔
    ∀D : Finset α, (∀x∈D,x∉C) → ∃g : G,(∀x∈D,g.val x=x) ∧ s.map g.val.toEmbedding=t := by
  constructor
  · intro h D hD
    obtain ⟨g,hg,fix,move⟩ := h D hD
    exact ⟨⟨g,hg⟩,fix,Finset.ext (fun z=>Finset.mem_map.trans (move z))⟩
  · intro h D hD
    obtain ⟨g,fix,move⟩ := h D hD
    exact ⟨g.val,g.property,fix,fun z=>by rw [←move]; exact (Finset.mem_map (f:=g.val.toEmbedding) (b:=z) (s:=s)).symm⟩

def exteriorSetSetoid (G : Subgroup (Equiv.Perm α)) (C : Set α) (m : ℕ) : Setoid (LocalSets C m) where
  r x y := ExteriorSetTypeEq G C x.val.val y.val.val
  iseqv := by
    refine ⟨?_,?_,?_⟩
    · intro x; apply exterior_set_eq_map.mpr; intro D _; exact ⟨1,by simp,Finset.map_refl⟩
    · intro x y he; apply exterior_set_eq_map.mpr; intro D hD
      obtain ⟨g,hfix,hmove⟩ := exterior_set_eq_map.mp he D hD
      refine ⟨g⁻¹,fun z hz=>?_,?_⟩
      · change g.val.symm z=z
        simpa only [Equiv.symm_apply_apply] using (congrArg g.val.symm (hfix z hz)).symm
      · rw [←hmove,Finset.map_map]; simp
    · intro x y z xy yz; apply exterior_set_eq_map.mpr; intro D hD
      obtain ⟨g,hg,first⟩ := exterior_set_eq_map.mp xy D hD
      obtain ⟨h,hh,second⟩ := exterior_set_eq_map.mp yz D hD
      refine ⟨h*g,fun a ha=>(congrArg h.val (hg a ha)).trans (hh a ha),?_⟩
      rw [←second,←first,Finset.map_map]; rfl

abbrev ExteriorSetPalette (G : Subgroup (Equiv.Perm α)) (C : Set α) (m : ℕ) := Quotient (exteriorSetSetoid G C m)

/-- The non-equivariant local numbering supplied by the compression
lemma is equivalent to an honest embedding of *intrinsic* local types. -/
noncomputable def intrinsicPaletteEmbedding {C : Set α} {m K : ℕ}
    (col : LocalSets C m → Fin K) (correct : ∀x y, col x=col y ↔ ExteriorSetTypeEq G C x.val.val y.val.val) :
    ExteriorSetPalette G C m ↪ Fin K where
  toFun := Quotient.lift col (fun x y h=>(correct x y).mpr h)
  inj' := by
    intro x y h
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b => exact Quotient.sound ((correct a b).mp h)

noncomputable def translateLocalSet {C : Set α} (g : G) {m : ℕ} (x : LocalSets C m) : LocalSets (g.val '' C) m := by
  classical
  refine ⟨⟨x.val.val.map g.val.toEmbedding,(Finset.card_map _).trans x.val.property⟩,?_⟩
  intro z hz
  obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
  exact ⟨w,x.property w hw,rfl⟩

/-- Conjugate the actual stabilizer witnesses. Testing a finite exterior
D after transport means testing its exact inverse image before transport. -/
theorem exteriorSet_translate {C : Set α} (g : G) {m : ℕ} {x y : LocalSets C m}
    (eq : ExteriorSetTypeEq G C x.val.val y.val.val) :
    ExteriorSetTypeEq G (g.val '' C) (translateLocalSet g x).val.val (translateLocalSet g y).val.val := by
  classical
  apply exterior_set_eq_map.mpr
  intro D hD
  let E := D.map g.val.symm.toEmbedding
  have outside : ∀z∈E,z∉C := by
    rintro z hz hzC
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hz
    exact hD w hw ⟨_,hzC,g.val.apply_symm_apply _⟩
  obtain ⟨k,fix,move⟩ := exterior_set_eq_map.mp eq E outside
  let h := g*k*g⁻¹
  refine ⟨h,?_,?_⟩
  · intro z hz
    change g.val (k.val (g.val.symm z))=z
    exact (congrArg g.val (fix (g.val.symm z) (Finset.mem_map_of_mem g.val.symm.toEmbedding hz))).trans (g.val.apply_symm_apply z)
  · change (x.val.val.map g.val.toEmbedding).map h.val.toEmbedding=y.val.val.map g.val.toEmbedding
    rw [←move,Finset.map_map,Finset.map_map]
    apply congrArg (fun e : α ↪ α => x.val.val.map e)
    ext z
    change g.val (k.val (g.val.symm (g.val z)))=g.val (k.val z)
    rw [g.val.symm_apply_apply]

noncomputable def transportExteriorPalette {C : Set α} (g : G) (m : ℕ) :
    ExteriorSetPalette G C m → ExteriorSetPalette G (g.val '' C) m :=
  Quotient.map (translateLocalSet g) (fun _ _ h=>exteriorSet_translate g h)

#print axioms intrinsicPaletteEmbedding
#print axioms transportExteriorPalette
end KiwiLean.R418
```
