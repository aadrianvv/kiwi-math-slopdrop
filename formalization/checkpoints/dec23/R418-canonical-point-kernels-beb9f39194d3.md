# R418: genuine point-transposition and interalgebraicity blocks, strict quotient rank descent and every-model factor transfer

Strict intermediate results for R418. These do not assert either complete Cameron root limit. Restore each fenced source to the indicated `formalization/`-relative path with its final newline. The logs are produced by Lean v4.35.0 using `-j1 -DwarningAsError=true --error=hasSorry` and record the exact `.lean` and `.olean` SHA-256. The given files use the existing pinned project imports. ActionFactor is included as a dependency with a strict compile receipt; the public transfer theorem consuming it has a separate standard-axiom audit.

## `KiwiLean/R418/InvariantQuotientRank.lean`

```lean
import KiwiLean.R418.OmegaPartitionCongruences

/-! A nontrivial genuine quotient strictly lowers the finite orbital rank, including
when the quotient image itself is not closed. A diagonal word and an off-diagonal word
inside the same block cannot share their original orbit, but their images coincide.
This gives a real well-founded budget for recursive canonical quotient descent. -/
namespace KiwiLean.R418
open Finset
universe u
namespace OmegaShell
variable {α:Type u} {G:Subgroup (Equiv.Perm α)}

noncomputable def pairProjection (D:InvariantBlockSystem G) (Q:Subgroup (Equiv.Perm (Quotient D.val)))
    (contain:(classAction D).range≤Q) : RepeatedPairOrbits G → RepeatedPairOrbits Q :=
  Quotient.map (fun v i=>Quotient.mk D.val (v i)) (by
    rintro a b ⟨g,hg,_,move⟩
    let h:G:=⟨g,hg⟩
    exact ⟨classAction D h,contain ⟨h,rfl⟩,by simp,fun i=>congrArg (Quotient.mk D.val) (move i)⟩)

theorem pair_projection_surjective (D:InvariantBlockSystem G) (Q:Subgroup (Equiv.Perm (Quotient D.val)))
    (contain:(classAction D).range≤Q) : Function.Surjective (pairProjection D Q contain) := by
  intro o
  induction o using Quotient.inductionOn with
  | _ v =>
    refine ⟨Quotient.mk _ (fun i=>(v i).out),?_⟩
    exact congrArg (Quotient.mk (actionTupleSetoid Q (Fin 2))) (funext fun i=>(v i).out_eq)

theorem pair_projection_not_injective (D:InvariantBlockSystem G) (Q:Subgroup (Equiv.Perm (Quotient D.val)))
    (contain:(classAction D).range≤Q) {x y:α} (ne:x≠y) (same:D.val.r x y) :
    ¬Function.Injective (pairProjection D Q contain) := by
  intro inject
  let a:Fin 2→α:=fun _=>x
  let b:Fin 2→α:=Fin.cases x (fun _=>y)
  have he:pairProjection D Q contain (Quotient.mk _ a)=pairProjection D Q contain (Quotient.mk _ b) := by
    apply congrArg (Quotient.mk (actionTupleSetoid Q (Fin 2)))
    funext j
    induction j using Fin.cases with
    | zero => rfl
    | succ i => exact Quotient.sound same
  obtain ⟨g,_,_,hm⟩ := (show MatchOrbit G ∅ a b from Quotient.exact (inject he))
  exact ne ((hm 0).symm.trans (hm 1))

/-- Taking any genuine nontrivial invariant equivalence quotient drops the number
of *all* two-point orbit types strictly, even without any transitivity/closedness on
the given action. This explicit rank is available for further recognition arguments. -/
theorem invariant_quotient_strict_pair_rank [Infinite α] (oligo:∀n,Finite (TupleOrbits G α n))
    (D:InvariantBlockSystem G) (Q:Subgroup (Equiv.Perm (Quotient D.val))) (contain:(classAction D).range≤Q)
    (collapsed:∃x y,x≠y ∧ D.val.r x y) : Nat.card (RepeatedPairOrbits Q)<Nat.card (RepeatedPairOrbits G) := by
  let : Finite (RepeatedPairOrbits G):=finite_assignment_orbits G (Fin 2) (oligo _)
  let : Finite (RepeatedPairOrbits Q):=Finite.of_surjective _ (pair_projection_surjective D Q contain)
  let : Fintype (RepeatedPairOrbits G):=Fintype.ofFinite _
  let : Fintype (RepeatedPairOrbits Q):=Fintype.ofFinite _
  obtain ⟨x,y,ne,same⟩:=collapsed
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_lt_of_surjective_not_injective _
    (pair_projection_surjective D Q contain) (pair_projection_not_injective D Q contain ne same)

#print axioms pair_projection_not_injective
#print axioms invariant_quotient_strict_pair_rank
end OmegaShell
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:58:57Z
0e1d8be4d4df4f0a809ecb4d0411b34e00f47497e9427582f19df8d97c6a0c1b  KiwiLean/R418/InvariantQuotientRank.lean
'KiwiLean.R418.OmegaShell.pair_projection_not_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.OmegaShell.invariant_quotient_strict_pair_rank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT=0
END=2026-12-23T02:59:01Z
0e1d8be4d4df4f0a809ecb4d0411b34e00f47497e9427582f19df8d97c6a0c1b  KiwiLean/R418/InvariantQuotientRank.lean
46c74ba1dc631bb26adec279019ac622933600b7a49e9d8de3506030c2b3a3b6  .lake/build/lib/lean/KiwiLean/R418/InvariantQuotientRank.olean
```

## `KiwiLean/R418/InvariantQuotientOligomorphy.lean`

```lean
import KiwiLean.R418.InvariantQuotientRank

/-! Any true invariant congruence quotient has oligomorphic finite tuple ranks and
finitely many actual index-orbit representatives. This treats arbitrary original
congruences rather than only the persistent-patch quotient. -/
namespace KiwiLean.R418
open Finset
universe u
namespace OmegaShell
variable {α:Type u} {G:Subgroup (Equiv.Perm α)}

theorem quotient_tuple_orbits_embed (D:InvariantBlockSystem G) (Q:Subgroup (Equiv.Perm (Quotient D.val)))
    (contain:(classAction D).range≤Q) (n:ℕ) : Nonempty (TupleOrbits Q (Quotient D.val) n ↪ TupleOrbits G α n) := by
  classical
  let β:=Quotient D.val
  let π:=Quotient.mk D.val
  let sel:β↪α:=⟨Quotient.out,fun x y h=>x.out_eq.symm.trans ((congrArg π h).trans y.out_eq)⟩
  let f (o:TupleOrbits Q β n):TupleOrbits G α n:=Quotient.mk _ (o.out.trans sel)
  refine ⟨⟨f,?_⟩⟩
  intro x y he
  obtain ⟨g,hg⟩ := Quotient.exact (show Quotient.mk (MulAction.orbitRel G (Fin n↪α)) (x.out.trans sel)=Quotient.mk _ (y.out.trans sel) from he)
  let h:Q:=⟨classAction D g,contain ⟨g,rfl⟩⟩
  have move:h • y.out=x.out:=by
    ext i
    have H:=congrArg π (DFunLike.congr_fun hg i)
    calc h.val (y.out i)=h.val (π (y.out i).out):=congrArg h.val (y.out i).out_eq.symm
         _ = π (sel (x.out i)):=H
         _ = x.out i:=(x.out i).out_eq
  exact x.out_eq.symm.trans ((Quotient.sound (show MulAction.orbitRel Q (Fin n↪β) x.out y.out from ⟨h,move⟩)).trans y.out_eq)

theorem true_quotient_oligomorphic (D:InvariantBlockSystem G) (Q:Subgroup (Equiv.Perm (Quotient D.val)))
    (contain:(classAction D).range≤Q) (oligo:∀n,Finite (TupleOrbits G α n)) (n:ℕ) :
    Finite (TupleOrbits Q (Quotient D.val) n) := by
  let : Finite (TupleOrbits G α n):=oligo n
  let e:=(quotient_tuple_orbits_embed D Q contain n).some
  exact Finite.of_injective e e.injective

/-- Each real index can be carried to one of this finite set by an *original* element,
not merely by a permutation in the closed quotient image. -/
theorem actual_quotient_representatives [Infinite α] (D:InvariantBlockSystem G)
    (oligo:∀n,Finite (TupleOrbits G α n)) :
    ∃S:Finset (Quotient D.val),∀b,∃r∈S,∃g:G,classAction D g b=r := by
  classical
  let O:=Quotient (actionTupleSetoid G (Fin 1))
  let : Finite O:=finite_assignment_orbits G (Fin 1) (oligo _)
  let : Fintype O:=Fintype.ofFinite _
  let f (o:O):=Quotient.mk D.val (o.out 0)
  refine ⟨univ.image f,?_⟩
  intro b
  let a:Fin 1→α:=fun _=>b.out
  let o:O:=Quotient.mk _ a
  obtain ⟨g,hg,_,hm⟩ := (show MatchOrbit G ∅ o.out a from Quotient.exact (show Quotient.mk _ o.out=Quotient.mk _ a from o.out_eq))
  let h:G:=⟨g,hg⟩
  refine ⟨f o,mem_image_of_mem _ (mem_univ _),h⁻¹,?_⟩
  calc classAction D h⁻¹ b=classAction D h⁻¹ (Quotient.mk D.val b.out):=congrArg _ b.out_eq.symm
       _ = f o:=congrArg (Quotient.mk D.val) (g.symm_apply_eq.mpr (hm 0).symm)

#print axioms true_quotient_oligomorphic
#print axioms actual_quotient_representatives
end OmegaShell
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T03:03:10Z
636d57e85b967e3c832f664712fb96994807b7ef8c2cb1ef41bc9f48a7d8cc48  KiwiLean/R418/InvariantQuotientOligomorphy.lean
'KiwiLean.R418.OmegaShell.true_quotient_oligomorphic' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.OmegaShell.actual_quotient_representatives' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T03:03:13Z
636d57e85b967e3c832f664712fb96994807b7ef8c2cb1ef41bc9f48a7d8cc48  KiwiLean/R418/InvariantQuotientOligomorphy.lean
c2ee23412b9d946a06af5903a97a5dd6dbaca2ccd379acf8d54f1a41fb2b822d  .lake/build/lib/lean/KiwiLean/R418/InvariantQuotientOligomorphy.olean
```

## `KiwiLean/R418/IntrinsicTranspositionFibres.lean`

```lean
import KiwiLean.R418.OmegaPartitionCongruences
import Mathlib.GroupTheory.Perm.ClosureSwap
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-! A canonical symmetry shell obtained from the action alone. Two points are in the
same block exactly if their literal transposition belongs to the group. In the closed
action every simultaneous permutation preserving all these blocks belongs to the group:
only a finite list needs to be matched, using single transpositions. This gives
genuine independent block symmetry without assuming a partition theorem. -/
namespace KiwiLean.R418
open Finset
universe u
namespace IntrinsicTranspositions
variable {α:Type u} [DecidableEq α]

def relation (G:Subgroup (Equiv.Perm α)) : Setoid α where
  r x y := Equiv.swap x y∈G
  iseqv := ⟨fun x=>by rw [Equiv.swap_self]; exact G.one_mem,
    fun {x y} h=>(Equiv.swap_comm x y) ▸ h,fun xy yz=>SubmonoidClass.swap_mem_trans G xy yz⟩

theorem swap_image_iff (G:Subgroup (Equiv.Perm α)) (g:G) (x y:α) :
    Equiv.swap (g.val x) (g.val y)∈G ↔ Equiv.swap x y∈G := by
  have move (h:G) (a b:α) (hs:Equiv.swap a b∈G) : Equiv.swap (h.val a) (h.val b)∈G := by
    rw [Equiv.swap_apply_apply]; exact G.mul_mem (G.mul_mem h.property hs) (G.inv_mem h.property)
  refine ⟨fun k=>?_,move g x y⟩
  have e:=move g⁻¹ (g.val x) (g.val y) k
  change Equiv.swap (g.val.symm (g.val x)) (g.val.symm (g.val y))∈G at e
  simpa only [Equiv.symm_apply_apply] using e

def blocks (G:Subgroup (Equiv.Perm α)) : InvariantBlockSystem G :=
  ⟨relation G,swap_image_iff G⟩

private theorem swap_preserves (D:Setoid α) {a b:α} (same:D.r a b) (x:α) :
    D.r (Equiv.swap a b x) x := by
  by_cases left:x=a
  · subst x; rw [Equiv.swap_apply_left]; exact D.symm same
  by_cases right:x=b
  · subst x; rw [Equiv.swap_apply_right]; exact same
  rw [Equiv.swap_apply_of_ne_of_ne left right]

/-- Finite interpolation uses no closure/saturation assumption on the initial group and
works for arbitrary-cardinality block families. The interpolating word never crosses a block. -/
theorem interpolate (G:Subgroup (Equiv.Perm α)) (D:Setoid α)
    (swaps:∀ ⦃x y:α⦄,D.r x y→Equiv.swap x y∈G)
    (p:Equiv.Perm α) (inside:∀x,D.r (p x) x) (S:Finset α) :
    ∃h:G,(∀x,D.r (h.val x) x) ∧ ∀x∈S,h.val x=p x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,fun x=>D.refl x,by simp⟩
  | @insert a S fresh ih =>
    obtain ⟨h,hh,matchP⟩ := ih
    have same := D.trans (hh a) (D.symm (inside a))
    let swap := Equiv.swap (h.val a) (p a)
    let k:G := ⟨swap,swaps same⟩
    refine ⟨k*h,fun x=>D.trans (swap_preserves D same (h.val x)) (hh x),?_⟩
    intro x hx
    rcases mem_insert.mp hx with rfl|prior
    · exact Equiv.swap_apply_left _ _
    · have ne:x≠a := ne_of_mem_of_not_mem prior fresh
      change Equiv.swap (h.val a) (p a) (h.val x)=p x
      rw [Equiv.swap_apply_of_ne_of_ne (fun eq=>ne (h.val.injective eq)) (fun eq=>ne (p.injective ((matchP x prior).symm.trans eq)))]
      exact matchP x prior

/-- All independent in-class motions lie in the actual finite-agreement closure,
even simultaneously on arbitrarily many infinite blocks. -/
theorem contains_all_block_permutations (G:Subgroup (Equiv.Perm α)) (p:Equiv.Perm α)
    (inside:∀x,(blocks G).val.r (p x) x) : p∈finiteAgreementClosure G := by
  intro S
  obtain ⟨h,_,eq⟩ := interpolate G (blocks G).val (fun {_ _} h=>h) p inside S
  exact ⟨h.val,h.property,eq⟩

omit [DecidableEq α] in
private theorem same_class_extended (D:Setoid α) (b:Quotient D)
    (p:Equiv.Perm (OccupiedSetPattern.cells (Quotient.mk D) b)) (x:α) :
    D.r (p.viaEmbedding (Function.Embedding.subtype _) x) x := by
  let C:=OccupiedSetPattern.cells (Quotient.mk D) b
  let e:=Function.Embedding.subtype (·∈C)
  by_cases ok:x∈C
  · let t:C:=⟨x,ok⟩
    have inC:D.r (p t).val x:=Quotient.exact ((p t).property.trans (show Quotient.mk D x=b from ok).symm)
    exact (congrArg (fun z=>D.r z x) (p.viaEmbedding_apply e t)).mpr inC
  · have off:x∉Set.range e:=by rintro ⟨y,eq⟩; exact ok (eq ▸ y.property)
    exact (congrArg (fun z=>D.r z x) (p.viaEmbedding_apply_of_notMem e x off)).mpr (D.refl x)

/-- Realise any requested full permutation on one genuine transposition block,
fixing its entire complement, in the closed original group. -/
theorem supported_on_canonical_fibre (G:Subgroup (Equiv.Perm α)) (closed:finiteAgreementClosure G=G)
    (b:Quotient (blocks G).val) (p:Equiv.Perm (OccupiedSetPattern.cells (Quotient.mk (blocks G).val) b)) :
    p.viaEmbedding (Function.Embedding.subtype _)∈G :=
  (show finiteAgreementClosure G≤G from closed.le)
    (contains_all_block_permutations G _ (same_class_extended (blocks G).val b p))

#print axioms interpolate
#print axioms contains_all_block_permutations
#print axioms supported_on_canonical_fibre
end IntrinsicTranspositions
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T03:03:28Z
a6255eaa781d20911883e8a5b4e4d1ecdb0a3ff1f1272da7058c604d948dde14  KiwiLean/R418/IntrinsicTranspositionFibres.lean
'KiwiLean.R418.IntrinsicTranspositions.interpolate' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.IntrinsicTranspositions.contains_all_block_permutations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R418.IntrinsicTranspositions.supported_on_canonical_fibre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT=0
END=2026-12-23T03:03:32Z
a6255eaa781d20911883e8a5b4e4d1ecdb0a3ff1f1272da7058c604d948dde14  KiwiLean/R418/IntrinsicTranspositionFibres.lean
af69ac0d7ca2e6aa42111f939c52a8abd22102ddbbb99d76380568ed01dc7598  .lake/build/lib/lean/KiwiLean/R418/IntrinsicTranspositionFibres.olean
```

## `KiwiLean/R418/FiniteTranspositionQuotient.lean`

```lean
import KiwiLean.R418.IntrinsicTranspositionFibres
import KiwiLean.R418.CellularBothRates

/-! Automatic cellular recognition with no supplied decomposition: count how many
canonical classes are determined by the actual point transpositions. If there are
finitely many, arbitrary exceptional finite classes and countable infinite classes
assemble into a native shell, and the original exact Cameron roots follow. -/
namespace KiwiLean.R418
open OccupiedSetPattern OmegaShell Filter
open scoped NNReal ENNReal Topology
universe u
namespace IntrinsicTranspositions
variable {α β:Type u}

abbrev InfiniteIndices (π:α→β) := {r:β // Infinite (cells π r)}
noncomputable def coarse (π:α→β) (x:α) : Option (InfiniteIndices π) :=
  by classical exact if h:Infinite (cells π (π x)) then some ⟨π x,h⟩ else none

private theorem coarse_some (π:α→β) (x:α) (i:InfiniteIndices π) : coarse π x=some i ↔ π x=i.val := by
  classical
  unfold coarse
  split_ifs with h
  · exact ⟨fun e=>congrArg Subtype.val (Option.some.inj e),fun e=>congrArg some (Subtype.ext e)⟩
  · exact ⟨fun e=>by contradiction,fun e=>False.elim (h (e ▸ i.property))⟩

private theorem coarse_exception_finite [Finite β] (π:α→β) : Finite (Exceptional (coarse π)) := by
  classical
  let J := {r:β // Finite (cells π r)}
  let : ∀j:J,Finite (cells π j.val) := fun j=>j.property
  have cap (x:Exceptional (coarse π)) : Finite (cells π (π x.val)) := by
    apply not_infinite_iff_finite.mp
    intro huge
    have H := (coarse_some π x.val ⟨π x.val,huge⟩).mpr rfl
    rw [x.property] at H; contradiction
  let e (x:Exceptional (coarse π)) : (j:J)×cells π j.val := ⟨⟨π x.val,cap x⟩,⟨x.val,rfl⟩⟩
  exact Finite.of_injective e (fun x y eq=>Subtype.ext (congrArg (fun h:(j:J)×cells π j.val=>h.2.val) eq))

private theorem coarse_infinite (π:α→β) (i:InfiniteIndices π) : Infinite (SortFibre (coarse π) i) := by
  let : Infinite (cells π i.val) := i.property
  let e (x:cells π i.val) : SortFibre (coarse π) i := ⟨x.val,(coarse_some π x.val i).mpr x.property⟩
  exact Infinite.of_injective e (fun x y h=>Subtype.ext (congrArg (fun y:SortFibre (coarse π) i=>y.val) h))

/-- Finitely many arbitrarily-sized, possibly nonisomorphic cells. All infinite cells
receive native sorts; all finite cells contribute a *deduced* finite exceptional set. -/
theorem finite_full_block_group_generated [Finite β] [Countable α] (π:α→β) (G:Subgroup (Equiv.Perm α))
    (all:∀p:Equiv.Perm α,(∀x,π (p x)=π x)→p∈G) : CellularGenerated G := by
  classical
  let s:=coarse π
  let : Finite (Exceptional s) := coarse_exception_finite π
  let : ∀i,Infinite (SortFibre s i) := coarse_infinite π
  have moves:NativeShellMoves G.subtype s := by
    intro i f
    let V:=SortFibre s i
    let e:V↪α := Function.Embedding.subtype _
    let p:=f.viaEmbedding e
    have keep:∀x,π (p x)=π x := by
      intro x
      by_cases good:s x=some i
      · let y:V:=⟨x,good⟩
        change π (f.viaEmbedding e (e y))=π x
        rw [f.viaEmbedding_apply]
        exact ((coarse_some π _ i).mp (f y).property).trans ((coarse_some π _ i).mp good).symm
      · rw [show p x=x from f.viaEmbedding_apply_of_notMem e x (by rintro ⟨y,h⟩; exact good (h ▸ y.property))]
    refine ⟨⟨p,all p keep⟩,fun x=>f.viaEmbedding_apply e x,?_⟩
    intro x hx
    exact f.viaEmbedding_apply_of_notMem e x (by rintro ⟨y,h⟩; exact hx (h ▸ y.property))
  exact cellular_of_native_omega_partition G.subtype s moves G (by rintro _ ⟨g,rfl⟩; exact g.property)

/-- Canonical test on the original group itself. Finite-index symmetry or compatible
component coordinatizations have not been postulated. -/
theorem finite_transposition_quotient_generated [Countable α] [DecidableEq α] (G:Subgroup (Equiv.Perm α))
    (closed:finiteAgreementClosure G=G) [Finite (Quotient (blocks G).val)] : CellularGenerated G := by
  apply finite_full_block_group_generated (Quotient.mk (blocks G).val) G
  intro p same
  apply (show finiteAgreementClosure G≤G from closed.le)
  exact contains_all_block_permutations G p (fun x=>Quotient.exact (same x))

/-- Sharp original (0,1) from finitely many canonical swap classes, without a separate
oligomorphy hypothesis or an input hierarchy. -/
theorem finite_transposition_quotient_both_rates [Countable α] [Infinite α] [DecidableEq α]
    (G:Subgroup (Equiv.Perm α)) (closed:finiteAgreementClosure G=G) [Finite (Quotient (blocks G).val)] :
    (∀n,Finite (TupleOrbits G α n) ∧ Finite (SetOrbits G α n)) ∧
    Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 0) ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 1) :=
  cameron_limits_on_cellular (finite_transposition_quotient_generated G closed)

#print axioms finite_full_block_group_generated
#print axioms finite_transposition_quotient_both_rates
end IntrinsicTranspositions
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T03:08:15Z
45f063f3c6449f70a06df9391c5d21705673051366118107c9b96b7bd67d68ce  KiwiLean/R418/FiniteTranspositionQuotient.lean
'KiwiLean.R418.IntrinsicTranspositions.finite_full_block_group_generated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R418.IntrinsicTranspositions.finite_transposition_quotient_both_rates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT=0
END=2026-12-23T03:08:19Z
45f063f3c6449f70a06df9391c5d21705673051366118107c9b96b7bd67d68ce  KiwiLean/R418/FiniteTranspositionQuotient.lean
87fb5194c4dfcdfe918f3df15d65c2103abe309985f43e202e97b208c73253d8  .lake/build/lib/lean/KiwiLean/R418/FiniteTranspositionQuotient.olean
```

## `KiwiLean/R418/IntrinsicAlgebraicity.lean`

```lean
import KiwiLean.R418.InvariantPartitionHeight

/-! Algebraicity and interalgebraicity from a permutation action, without model
classification. A point belongs to the algebraic closure of another iff its orbit
under the true point stabiliser is finite. Equivariant finite-valued correspondences
give a convenient compositional description; they are proved equivalent, not assumed.
Finite pair-orbit rank makes every one-point algebraic closure genuinely finite. -/
namespace KiwiLean.R418
open Finset
universe u
namespace IntrinsicAlgebraicity
variable {α:Type u}

structure Correspondence (G:Subgroup (Equiv.Perm α)) where
  row : α→Finset α
  invariant : ∀g:G,∀x y,g.val y∈row (g.val x) ↔ y∈row x

def Algebraic (G:Subgroup (Equiv.Perm α)) (x y:α) : Prop := ∃R:Correspondence G, y∈R.row x

theorem algebraic_refl (G:Subgroup (Equiv.Perm α)) (x:α):Algebraic G x x := by
  classical
  let R:Correspondence G:=⟨fun a=>{a},by intro g a b; simpa only [mem_singleton] using g.val.injective.eq_iff⟩
  exact ⟨R,mem_singleton_self _⟩

theorem algebraic_image_iff (G:Subgroup (Equiv.Perm α)) (g:G) (x y:α):
    Algebraic G (g.val x) (g.val y) ↔ Algebraic G x y :=
  ⟨fun ⟨R,h⟩=>⟨R,(R.invariant g x y).mp h⟩,fun ⟨R,h⟩=>⟨R,(R.invariant g x y).mpr h⟩⟩

theorem algebraic_trans (G:Subgroup (Equiv.Perm α)) {x y z:α} (one:Algebraic G x y) (two:Algebraic G y z) :
    Algebraic G x z := by
  classical
  obtain ⟨R,xy⟩ := one
  obtain ⟨S,yz⟩ := two
  let T:Correspondence G:=⟨fun a=>(R.row a).biUnion S.row,by
    intro g a b
    constructor
    · intro h
      obtain ⟨v,hv,hb⟩:=mem_biUnion.mp h
      obtain ⟨w,rfl⟩:=g.val.surjective v
      exact mem_biUnion.mpr ⟨w,(R.invariant g a w).mp hv,(S.invariant g w b).mp hb⟩
    · intro h
      obtain ⟨v,hv,hb⟩:=mem_biUnion.mp h
      exact mem_biUnion.mpr ⟨g.val v,(R.invariant g a v).mpr hv,(S.invariant g v b).mpr hb⟩⟩
  exact ⟨T,mem_biUnion.mpr ⟨y,xy,yz⟩⟩

def interalgebraicBlocks (G:Subgroup (Equiv.Perm α)) : InvariantBlockSystem G :=
  ⟨⟨fun x y=>Algebraic G x y ∧ Algebraic G y x,
      fun x=>⟨algebraic_refl G x,algebraic_refl G x⟩,fun h=>h.symm,
      fun h k=>⟨algebraic_trans G h.1 k.1,algebraic_trans G k.2 h.2⟩⟩,
    fun g x y=>and_congr (algebraic_image_iff G g x y) (algebraic_image_iff G g y x)⟩

def fixedOrbit (G:Subgroup (Equiv.Perm α)) (x y:α) : Set α := {z|∃g:G,g.val x=x ∧ g.val y=z}

theorem finite_stabilizer_orbit_iff (G:Subgroup (Equiv.Perm α)) (x y:α) :
    (fixedOrbit G x y).Finite ↔ Algebraic G x y := by
  classical
  constructor
  · intro small
    let edge (a:α):Set α:={b|∃g:G,g.val x=a ∧ g.val y=b}
    have fin (a:α):(edge a).Finite:=by
      by_cases existsMove:∃g:G,g.val x=a
      · obtain ⟨g,ga⟩:=existsMove
        apply (small.image g.val).subset
        rintro b ⟨h,ha,rfl⟩
        refine ⟨(g⁻¹*h).val y,⟨g⁻¹*h,?_,rfl⟩,?_⟩
        · change g.val.symm (h.val x)=x
          exact g.val.symm_apply_eq.mpr (ha.trans ga.symm)
        · exact g.val.apply_symm_apply _
      · apply Set.finite_empty.subset
        rintro b ⟨g,ga,_⟩; exact (existsMove ⟨g,ga⟩).elim
    let R:Correspondence G:=⟨fun a=>(fin a).toFinset,by
      intro g a b
      simp only [Set.Finite.mem_toFinset]
      constructor
      · rintro ⟨h,ha,hb⟩
        refine ⟨g⁻¹*h,?_,?_⟩
        · exact g.val.symm_apply_eq.mpr ha
        · exact g.val.symm_apply_eq.mpr hb
      · rintro ⟨h,ha,hb⟩
        exact ⟨g*h,congrArg g.val ha,congrArg g.val hb⟩⟩
    exact ⟨R,(fin x).mem_toFinset.mpr ⟨1,rfl,rfl⟩⟩
  · rintro ⟨R,h⟩
    apply (R.row x).finite_toSet.subset
    rintro z ⟨g,hx,rfl⟩
    exact hx ▸ (R.invariant g x y).mpr h

/-- All individually finite stabilizer orbits combined are still finite. A single
equivariant finite-valued relation from each genuine pair orbit is enough. -/
theorem finite_point_algebraic_closure [Infinite α] (G:Subgroup (Equiv.Perm α))
    (oligo:∀n,Finite (TupleOrbits G α n)) (x:α) : {y|Algebraic G x y}.Finite := by
  classical
  let W:=RepeatedPairOrbits G
  let : Finite W:=finite_assignment_orbits G (Fin 2) (oligo _)
  let O:Type u:={o:W // Algebraic G (o.out 0) (o.out 1)}
  let : Fintype O:=Fintype.ofFinite _
  choose R ok using (fun o:O=>o.property)
  let A:=univ.biUnion (fun o:O=>(R o).row x)
  apply A.finite_toSet.subset
  intro y h
  let v:Fin 2→α:=Fin.cases x (fun _=>y)
  let q:W:=Quotient.mk _ v
  obtain ⟨g,hg,_,hm⟩ := (show MatchOrbit G ∅ q.out v from Quotient.exact (show Quotient.mk _ q.out=Quotient.mk _ v from q.out_eq))
  let a:G:=⟨g,hg⟩
  have xh:g (q.out 0)=x:=hm 0
  have yh:g (q.out 1)=y:=hm 1
  let o:O:=⟨q,(algebraic_image_iff G a _ _).mp (by change Algebraic G (g (q.out 0)) (g (q.out 1)); rwa [xh,yh])⟩
  have use: g (q.out 1)∈(R o).row (g (q.out 0)) := ((R o).invariant a _ _).mpr (ok o)
  exact mem_biUnion.mpr ⟨o,mem_univ _,xh ▸ yh ▸ use⟩

/-- No assumption of a uniform bound or separate algebraicity theory. -/
theorem finite_interalgebraic_classes [Infinite α] (G:Subgroup (Equiv.Perm α))
    (oligo:∀n,Finite (TupleOrbits G α n)) (b:Quotient (interalgebraicBlocks G).val):
    Finite {x:α // Quotient.mk (interalgebraicBlocks G).val x=b} := by
  let A:= {y|Algebraic G b.out y}
  let : Finite A:=(finite_point_algebraic_closure G oligo b.out).to_subtype
  let f (x:{x:α // Quotient.mk (interalgebraicBlocks G).val x=b}) : A :=
    ⟨x.val,(show (interalgebraicBlocks G).val.r x.val b.out from Quotient.exact (x.property.trans b.out_eq.symm)).2⟩
  exact Finite.of_injective f (fun x y he=>Subtype.ext (congrArg (fun a:A=>a.val) he))

#print axioms finite_stabilizer_orbit_iff
#print axioms finite_point_algebraic_closure
#print axioms finite_interalgebraic_classes
end IntrinsicAlgebraicity
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T03:02:33Z
5787bb014a636d130832fc9b619e00e073118f8bcb1e9ea4e5cfffefe321113f  KiwiLean/R418/IntrinsicAlgebraicity.lean
'KiwiLean.R418.IntrinsicAlgebraicity.finite_stabilizer_orbit_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R418.IntrinsicAlgebraicity.finite_point_algebraic_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'KiwiLean.R418.IntrinsicAlgebraicity.finite_interalgebraic_classes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT=0
END=2026-12-23T03:02:36Z
5787bb014a636d130832fc9b619e00e073118f8bcb1e9ea4e5cfffefe321113f  KiwiLean/R418/IntrinsicAlgebraicity.lean
c243a326fd8403178c597ba483cd1bd0e9e815c1702ce64a5b6187c678a57a61  .lake/build/lib/lean/KiwiLean/R418/IntrinsicAlgebraicity.olean
```

## `KiwiLean/R418/ActionFactor.lean`

```lean
import KiwiLean.R418.ModelTupleOrders

/-! A true onto equivariant factor. No action surjectivity (the genuine quotient image
need only be dense) or compatible section is necessary for pulling back a finite test. -/
namespace KiwiLean.R418.CanonicalLayers
universe u
variable {α β γ:Type u}

def Factor (G:Subgroup (Equiv.Perm α)) (Q:Subgroup (Equiv.Perm β)) : Prop :=
  ∃ (π:α→β) (ρ:G→*Q), Function.Surjective π ∧ ∀g:G,∀x,π (g.val x)=(ρ g).val (π x)

theorem Factor.refl (G:Subgroup (Equiv.Perm α)):Factor G G :=
  ⟨id,MonoidHom.id _,Function.surjective_id,fun _ _=>rfl⟩

theorem Factor.trans {G:Subgroup (Equiv.Perm α)} {Q:Subgroup (Equiv.Perm β)} {U:Subgroup (Equiv.Perm γ)}
    (a:Factor G Q) (b:Factor Q U):Factor G U := by
  obtain ⟨π,ρ,onto,comm⟩:=a
  obtain ⟨π',ρ',onto',comm'⟩:=b
  exact ⟨π'∘π,ρ'.comp ρ,onto'.comp onto,fun g x=>(congrArg π' (comm g x)).trans (comm' (ρ g) _)⟩

end KiwiLean.R418.CanonicalLayers
```

### Strict receipt

```text
START=2026-12-23T03:03:17Z
09b7f7c87c84fd436794dfb688eaa9577757395f572a7d056cb3ae587a6ef61a  KiwiLean/R418/ActionFactor.lean
EXIT=0
END=2026-12-23T03:03:20Z
09b7f7c87c84fd436794dfb688eaa9577757395f572a7d056cb3ae587a6ef61a  KiwiLean/R418/ActionFactor.lean
631bb5b4cf35edb12576420faeb9cc2680c0b472c974bd65ed2594f62099e144  .lake/build/lib/lean/KiwiLean/R418/ActionFactor.olean
```

## `KiwiLean/R418/DefinableFactorTransfer.lean`

```lean
import KiwiLean.R418.ActionFactor

/-! On canonical oligomorphic actions any finite-coordinate relation invariant in
a genuine equivariant factor pulls back to one actual source formula by a finite
union of true orbital atoms. Therefore ordinary stability and omission of classical
coding pass to such factors, even with no finite bound on the fibres and even if their
images in the target group are not closed. -/
namespace KiwiLean.R418
open FirstOrder FirstOrder.Language
open scoped FirstOrder
universe u
namespace CanonicalLayers
variable {α β:Type u} {G:Subgroup (_root_.Equiv.Perm α)} {Q:Subgroup (_root_.Equiv.Perm β)}

theorem factor_formula [Infinite α] (oligo:∀n,Finite (TupleOrbits G α n)) (π:α→β) (ρ:G→*Q)
    (comm:∀g:G,∀x,π (g.val x)=(ρ g).val (π x)) {τ:Type} [Fintype τ] (ψ:(actionLanguage Q).Formula τ) :
    ∃φ:(actionLanguage G).Formula τ,∀v:τ→α,φ.Realize v ↔ ψ.Realize (π∘v) := by
  let W:=Quotient (actionTupleSetoid G τ)
  let : Finite W:=finite_assignment_orbits G τ (oligo _)
  let O:Type u:={o:W // ψ.Realize (π∘o.out)}
  have respects (a b:τ→α) (h:MatchOrbit G ∅ a b):ψ.Realize (π∘a) ↔ ψ.Realize (π∘b) := by
    obtain ⟨g,hg,_,hm⟩:=h
    let h:G:=⟨g,hg⟩
    exact (same_formulas_iff_match Q _ _).mpr ⟨(ρ h).val,(ρ h).property,by simp,
      fun i=>(comm h _).symm.trans (congrArg π (hm i))⟩ ψ
  refine ⟨Formula.iSup (fun o:O=>orbitAtom G o.val.out),?_⟩
  intro v
  rw [Formula.realize_iSup]
  constructor
  · rintro ⟨o,good⟩
    exact (respects _ _ ((realize_orbitAtom G _ _).mp good)).mp o.property
  · intro rv
    let o:W:=Quotient.mk _ v
    have moved:MatchOrbit G ∅ o.out v:=Quotient.exact (show Quotient.mk _ o.out=Quotient.mk _ v from o.out_eq)
    let t:O:=⟨o,(respects _ _ moved).mpr rv⟩
    exact ⟨t,(realize_orbitAtom G _ _).mpr moved⟩

theorem Factor.stable_no_coding [Infinite α] [Infinite β] (F:Factor G Q)
    (oligo:∀n,Finite (TupleOrbits G α n)) (qfin:∀n,Finite (TupleOrbits Q β n))
    (stable:TheoryStableByOrder (actionLanguage G) ((actionLanguage G).completeTheory α))
    (nocode:¬TheoryHasCoding (actionLanguage G) ((actionLanguage G).completeTheory α)) :
    TheoryStableByOrder (actionLanguage Q) ((actionLanguage Q).completeTheory β) ∧
    ¬TheoryHasCoding (actionLanguage Q) ((actionLanguage Q).completeTheory β) := by
  classical
  obtain ⟨π,ρ,sur,comm⟩:=F
  let sel:=Function.surjInv sur
  have back (x:β):π (sel x)=x:=Function.rightInverse_surjInv sur x
  let M:=Theory.ModelType.of ((actionLanguage G).completeTheory α) α
  constructor
  · intro k w ψ half
    obtain ⟨φ,reads⟩:=factor_formula oligo π ρ comm ψ
    apply stable k w φ
    intro n
    obtain ⟨b,hb⟩:=tuple_order_in_original Q qfin ψ half n
    choose a ha using hb
    refine ⟨M,fun i=>sel∘a i,fun j=>sel∘b j,?_⟩
    intro i j
    let v:=Sum.elim Fin.elim0 (Sum.elim (sel∘a i) (sel∘b j))
    have ev:π∘v=Sum.elim Fin.elim0 (Sum.elim (a i) (b j)):=by
      funext t; rcases t with x|x|x; exact Fin.elim0 x; exact back _; exact back _
    exact (reads v).trans (ev ▸ ha i j)
  · rintro ⟨p,ψ,h⟩
    obtain ⟨φ,reads⟩:=factor_formula oligo π ρ comm ψ
    apply nocode
    refine ⟨p,φ,?_⟩
    intro m
    obtain ⟨N,t,A,B,C,c⟩:=h m
    obtain ⟨grid⟩:=formula_grid_in_original Q qfin N ψ t A B C c
    refine ⟨M,sel∘grid.params,fun i=>sel∘grid.left i,fun j=>sel∘grid.right j,sel∘grid.cell,?_⟩
    intro i j z
    let v:=gridTuple (sel∘grid.params) (sel∘grid.left i) (sel∘grid.right j) (sel (grid.cell z))
    have ev:π∘v=gridTuple grid.params (grid.left i) (grid.right j) (grid.cell z):=by
      funext u; rcases u with u|u|u|u <;> exact back _
    exact (reads v).trans (ev ▸ grid.detects i j z)

#print axioms factor_formula
#print axioms Factor.stable_no_coding
end CanonicalLayers
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T03:03:36Z
2a44a7c4c9133c728a96f74b60b9f749f0142be71e71d7895d19b29a0f187b2f  KiwiLean/R418/DefinableFactorTransfer.lean
'KiwiLean.R418.CanonicalLayers.factor_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.CanonicalLayers.Factor.stable_no_coding' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T03:03:40Z
2a44a7c4c9133c728a96f74b60b9f749f0142be71e71d7895d19b29a0f187b2f  KiwiLean/R418/DefinableFactorTransfer.lean
ce817f94a4b3bab72f1158892b35038d2e280275592eccefd78f414054752c12  .lake/build/lib/lean/KiwiLean/R418/DefinableFactorTransfer.olean
```

## `KiwiLean/R418/GenericTransportSwaps.lean`

```lean
import KiwiLean.R418.PointwisePermutationClosure

/-! Two genuine singleton transports, with the second fixing the first target, suffice to
realise an isolated point transposition in a closed group. The arbitrary finite exceptional
set is included among the already fixed test sites. -/
namespace KiwiLean.R418
open Finset
variable {α:Type*} [DecidableEq α]

/-- If all points outside D and B share one orbit after D is fixed, every individual
transposition of points outside B belongs to the closed group, even when B is nonempty. -/
theorem point_swap_of_generic_transports (G:Subgroup (Equiv.Perm α)) (close:finiteAgreementClosure G=G) (B:Finset α)
    (generic:∀D:Finset α,∀x∉D, x∉B→∀y∉D,y∉B→∃g:G,(∀t∈D,g.val t=t) ∧ g.val x=y)
    {x y:α} (xb:x∉B) (yb:y∉B) : Equiv.swap x y∈G := by
  by_cases eq:x=y
  · subst y; rw [Equiv.swap_self]; exact G.one_mem
  apply (show finiteAgreementClosure G≤G from close.le)
  intro S
  let T:=(S∪B)\({x,y}:Finset α)
  have xf:x∉T:=fun h=>(mem_sdiff.mp h).2 (mem_insert_self _ _)
  have yf:y∉T:=fun h=>(mem_sdiff.mp h).2 (mem_insert_of_mem (mem_singleton_self _))
  have bt:B⊆T:=by
    intro b hb
    apply mem_sdiff.mpr ⟨mem_union_right _ hb,?_⟩
    simp only [mem_insert,mem_singleton]
    exact fun h=>h.elim (fun h=>xb (h ▸ hb)) (fun h=>yb (h ▸ hb))
  obtain ⟨g,fg,move⟩:=generic T x xf xb y yf yb
  have tne:g.val y≠y:=fun h=>eq (g.val.injective (move.trans h.symm))
  have tf:g.val y∉T:=by
    intro ht
    have same:=g.val.injective (fg _ ht)
    exact yf (same ▸ ht)
  let U:=insert y T
  have xi:x∉U:=fun h=>(mem_insert.mp h).elim eq xf
  have ti:g.val y∉U:=fun h=>(mem_insert.mp h).elim tne tf
  obtain ⟨k,fk,finish⟩:=generic U (g.val y) ti (fun h=>tf (bt h)) x xi xb
  let p:=k*g
  refine ⟨p.val,p.property,?_⟩
  intro t ht
  by_cases left:t=x
  · subst t
    change k.val (g.val x)=Equiv.swap x y x
    rw [move,Equiv.swap_apply_left]
    exact fk _ (mem_insert_self _ _)
  by_cases right:t=y
  · subst t
    exact finish.trans (Equiv.swap_apply_right _ _).symm
  have tt:t∈T:=mem_sdiff.mpr ⟨mem_union_left _ ht,by simpa only [mem_insert,mem_singleton,not_or] using And.intro left right⟩
  change k.val (g.val t)=Equiv.swap x y t
  rw [fg _ tt,Equiv.swap_apply_of_ne_of_ne left right]
  exact fk _ (mem_insert_of_mem tt)

#print axioms point_swap_of_generic_transports
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T03:08:23Z
0c53274805f373389f417934920e6a454fb28d22eed49b55dc181794d0e099cf  KiwiLean/R418/GenericTransportSwaps.lean
'KiwiLean.R418.point_swap_of_generic_transports' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T03:08:26Z
0c53274805f373389f417934920e6a454fb28d22eed49b55dc181794d0e099cf  KiwiLean/R418/GenericTransportSwaps.lean
0213c9be2dc69e361a3d4188d7c8c7053ec0eda4b79ab778b4be5e5c83f0dd25  .lake/build/lib/lean/KiwiLean/R418/GenericTransportSwaps.olean
```

## Manifest

```json
[
  {
    "path": "KiwiLean/R418/InvariantQuotientRank.lean",
    "source_sha256": "0e1d8be4d4df4f0a809ecb4d0411b34e00f47497e9427582f19df8d97c6a0c1b",
    "olean_sha256": "46c74ba1dc631bb26adec279019ac622933600b7a49e9d8de3506030c2b3a3b6",
    "axioms": {
      "KiwiLean.R418.OmegaShell.pair_projection_not_injective": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.OmegaShell.invariant_quotient_strict_pair_rank": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/InvariantQuotientOligomorphy.lean",
    "source_sha256": "636d57e85b967e3c832f664712fb96994807b7ef8c2cb1ef41bc9f48a7d8cc48",
    "olean_sha256": "c2ee23412b9d946a06af5903a97a5dd6dbaca2ccd379acf8d54f1a41fb2b822d",
    "axioms": {
      "KiwiLean.R418.OmegaShell.true_quotient_oligomorphic": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.OmegaShell.actual_quotient_representatives": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/IntrinsicTranspositionFibres.lean",
    "source_sha256": "a6255eaa781d20911883e8a5b4e4d1ecdb0a3ff1f1272da7058c604d948dde14",
    "olean_sha256": "af69ac0d7ca2e6aa42111f939c52a8abd22102ddbbb99d76380568ed01dc7598",
    "axioms": {
      "KiwiLean.R418.IntrinsicTranspositions.interpolate": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.IntrinsicTranspositions.contains_all_block_permutations": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.IntrinsicTranspositions.supported_on_canonical_fibre": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/FiniteTranspositionQuotient.lean",
    "source_sha256": "45f063f3c6449f70a06df9391c5d21705673051366118107c9b96b7bd67d68ce",
    "olean_sha256": "87fb5194c4dfcdfe918f3df15d65c2103abe309985f43e202e97b208c73253d8",
    "axioms": {
      "KiwiLean.R418.IntrinsicTranspositions.finite_full_block_group_generated": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.IntrinsicTranspositions.finite_transposition_quotient_both_rates": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/IntrinsicAlgebraicity.lean",
    "source_sha256": "5787bb014a636d130832fc9b619e00e073118f8bcb1e9ea4e5cfffefe321113f",
    "olean_sha256": "c243a326fd8403178c597ba483cd1bd0e9e815c1702ce64a5b6187c678a57a61",
    "axioms": {
      "KiwiLean.R418.IntrinsicAlgebraicity.finite_stabilizer_orbit_iff": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.IntrinsicAlgebraicity.finite_point_algebraic_closure": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.IntrinsicAlgebraicity.finite_interalgebraic_classes": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/ActionFactor.lean",
    "source_sha256": "09b7f7c87c84fd436794dfb688eaa9577757395f572a7d056cb3ae587a6ef61a",
    "olean_sha256": "631bb5b4cf35edb12576420faeb9cc2680c0b472c974bd65ed2594f62099e144",
    "axioms": {}
  },
  {
    "path": "KiwiLean/R418/DefinableFactorTransfer.lean",
    "source_sha256": "2a44a7c4c9133c728a96f74b60b9f749f0142be71e71d7895d19b29a0f187b2f",
    "olean_sha256": "ce817f94a4b3bab72f1158892b35038d2e280275592eccefd78f414054752c12",
    "axioms": {
      "KiwiLean.R418.CanonicalLayers.factor_formula": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.CanonicalLayers.Factor.stable_no_coding": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/GenericTransportSwaps.lean",
    "source_sha256": "0c53274805f373389f417934920e6a454fb28d22eed49b55dc181794d0e099cf",
    "olean_sha256": "0213c9be2dc69e361a3d4188d7c8c7053ec0eda4b79ab778b4be5e5c83f0dd25",
    "axioms": {
      "KiwiLean.R418.point_swap_of_generic_transports": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  }
]
```

