# R418: actual quotient halfgraph shattering, canonical finite types, and marked labelled counting

Strict intermediate results for R418. These do not assert either complete Cameron root limit. Restore each fenced source to the indicated `formalization/`-relative path with its final newline. The logs are produced by Lean v4.35.0 using `-j1 -DwarningAsError=true --error=hasSorry` and record the exact `.lean` and `.olean` SHA-256. The given files use the existing pinned project imports.

## `KiwiLean/R418/VariableBlockShapes.lean`

```lean
import KiwiLean.R418.ShufflePositions
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Sigma.Basic
import Mathlib.Logic.Equiv.Sum

/-! Unequal occupancy sizes in the labelled assembly. The missing
product of interior factorials is obtained by an actual injection into
permutations of all n original positions; no estimate on typical sizes
nor an independent-choice assumption on components is used. -/
namespace KiwiLean.R418
open Finset

def OccupancyShapes (n : ℕ) {k : ℕ} (size : Fin k → ℕ) :=
  {f : Fin n → Fin k // ∀ i, Fintype.card {j // f j=i}=size i}

namespace OccupancyShapes
variable {n k : ℕ} {size : Fin k → ℕ}

noncomputable def orient (p : OccupancyShapes n size) : Fin n ≃ (Σ i, Fin (size i)) :=
  (Equiv.sigmaFiberEquiv p.val).symm.trans (Equiv.sigmaCongrRight (fun i=>Fintype.equivFinOfCardEq (p.property i)))

@[simp] theorem orient_fst (p : OccupancyShapes n size) (i : Fin n) : (orient p i).1=p.val i := rfl

/-- The arithmetic form needed in the EGF majorization; unlike a crude
`k^n` bound, this retains every local factorial at its original arity. -/
theorem card_mul_fiber_factorials_le (n : ℕ) {k : ℕ} (size : Fin k → ℕ) (total : ∑ i,size i=n) :
    Nat.card (OccupancyShapes n size) * (∏ i,(size i).factorial) ≤ n.factorial := by
  classical
  let E := Fintype.equivFinOfCardEq (show Fintype.card (Σ i,Fin (size i))=n by simpa only [Fintype.card_sigma,Fintype.card_fin] using total)
  let C := OccupancyShapes n size × ((i : Fin k) → Equiv.Perm (Fin (size i)))
  let code (r : C) : Equiv.Perm (Fin n) := ((orient r.1).trans (Equiv.sigmaCongrRight r.2)).trans E
  have inject : Function.Injective code := by
    rintro ⟨p,f⟩ ⟨q,h⟩ same
    have rel (z : Fin n) : (Equiv.sigmaCongrRight f) (orient p z) = (Equiv.sigmaCongrRight h) (orient q z) :=
      E.injective (congrArg (fun e : Equiv.Perm (Fin n) => e z) same)
    obtain rfl : p=q := Subtype.ext (funext (fun z=>congrArg Sigma.fst (rel z)))
    have fEq : f=h := by
      funext i
      apply Equiv.ext
      intro j
      have H := rel ((orient p).symm ⟨i,j⟩)
      rw [Equiv.apply_symm_apply] at H
      exact Fin.ext (congrArg (fun z : Σ i : Fin k, Fin (size i) => z.2.val) H)
    rw [fEq]
  have cap := Nat.card_le_card_of_injective code inject
  change Nat.card (OccupancyShapes n size × ((i : Fin k) → Equiv.Perm (Fin (size i))))≤Nat.card (Equiv.Perm (Fin n)) at cap
  simpa only [Nat.card_prod,Nat.card_pi,Nat.card_eq_fintype_card (α:=Equiv.Perm (Fin _)),Fintype.card_perm,Fintype.card_fin] using cap

#print axioms card_mul_fiber_factorials_le
end OccupancyShapes
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:19:08Z
bec1385f7b6e6da2f5e517d9780f44cc45f8a5ac9ee4581f01d89dee3859a45d  KiwiLean/R418/VariableBlockShapes.lean
'KiwiLean.R418.OccupancyShapes.card_mul_fiber_factorials_le' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:19:10Z
bec1385f7b6e6da2f5e517d9780f44cc45f8a5ac9ee4581f01d89dee3859a45d  KiwiLean/R418/VariableBlockShapes.lean
7a31e260631639f719fd12e2c1a3c87e35941ae1d370c0b7888a2d858cbe3f13  .lake/build/lib/lean/KiwiLean/R418/VariableBlockShapes.olean
```

## `KiwiLean/R418/LabelledOccupancy.lean`

```lean
import KiwiLean.R418.ActualOrbitExtension
import KiwiLean.R418.FinitePalette
import Mathlib.Data.Fintype.EquivFin

/-! True tuple orbits, with an independent ordering of their occupied
components. For a fixed position→component map, the component-list
orbit and the exterior local colours determine at most one marked tuple
orbit. This is the finite semidirect/twisted assembly step of (6); there
is no assumption of independent component automorphism groups. -/
namespace KiwiLean.R418
open Finset
variable {α β : Type*} (G : Subgroup (Equiv.Perm α)) (π : α→β)

noncomputable def occupiedLabels {n : ℕ} (u : Fin n ↪ α) : Finset β := by classical exact univ.image (π ∘ u)

private theorem mem_occupied {n : ℕ} (u : Fin n ↪ α) (j : Fin n) : π (u j)∈occupiedLabels π u := by
  classical exact mem_image_of_mem (π ∘ u) (mem_univ j)

/-- The extra marking is a bijection from k named slots onto the *true*
finite component support of the representative. Exactly k! markings
are available when that support has size k. -/
abbrev NamedOccupancy (n k : ℕ) := (o : TupleOrbits G α n) × (Fin k ≃ ↑(occupiedLabels π o.out))

noncomputable def namedLabel {n k : ℕ} (w : NamedOccupancy G π n k) : Fin k ↪ β :=
  w.2.toEmbedding.trans (Function.Embedding.subtype _)

noncomputable def positionLabel {n k : ℕ} (w : NamedOccupancy G π n k) (j : Fin n) : Fin k :=
  w.2.symm ⟨π (w.1.out j),mem_occupied π w.1.out j⟩

theorem named_position {n k : ℕ} (w : NamedOccupancy G π n k) (j : Fin n) :
    namedLabel G π w (positionLabel G π w j)=π (w.1.out j) := congrArg Subtype.val (w.2.apply_symm_apply _)

def occupancyFiberSize {n k : ℕ} (f : Fin n→Fin k) (i : Fin k) := Fintype.card {j // f j=i}

abbrev NamedOccupancyFiber {n k : ℕ} (f : Fin n→Fin k) := {w : NamedOccupancy G π n k // positionLabel G π w=f}

/-- Exact, specialized palettes can be obtained by `labelled_component_palette`;
`ρ` below is the true induced action on components in the application. -/
theorem labelled_occupancy_fiber_embed (ρ : G →* Equiv.Perm β)
    (commute : ∀ (g : G) x, π (g.val x)=ρ g (π x))
    (u : ℕ → ℕ) (palette : ∀ (c : β) m, ∃ col : PatchTuples {x | π x=c} m → Fin (u m),
      ∀ x y, col x=col y → ExteriorTupleTypeEq G {x | π x=c} x.val y.val)
    {n k : ℕ} (f : Fin n → Fin k) (onto : Function.Surjective f) :
    Nonempty (NamedOccupancyFiber G π f ↪ TupleOrbits ρ.range β k × ((i : Fin k) → Fin (u (occupancyFiberSize f i)))) := by
  classical
  let W := NamedOccupancyFiber G π f
  let O := TupleOrbits ρ.range β k
  let names (w : W) := namedLabel G π w.val
  let q (w : W) : O := Quotient.mk _ (names w)
  have align (w : W) : ∃ g : G, ∀ i, ρ g (names w i)=(q w).out i := by
    obtain ⟨h,hh⟩ := Quotient.exact (show Quotient.mk (MulAction.orbitRel ρ.range (Fin k ↪ β)) (q w).out=Quotient.mk _ (names w) from (q w).out_eq)
    obtain ⟨g,eg⟩ := h.property
    exact ⟨g,fun i => (congrArg (fun p : Equiv.Perm β=>p (names w i)) eg).trans (DFunLike.congr_fun hh i)⟩
  choose a ha using align
  let m := occupancyFiberSize f
  let ix (i : Fin k) := (Fintype.equivFin {j : Fin n // f j=i}).symm
  let X (w : W) := w.val.1.out.trans (a w).val.toEmbedding
  have atc (w : W) (j : Fin n) : π (X w j)=(q w).out (f j) := by
    calc π (X w j)=ρ (a w) (π (w.val.1.out j)) := commute _ _
         _ = ρ (a w) (names w (positionLabel G π w.val j)) := congrArg (ρ (a w)) (named_position G π w.val j).symm
         _ = (q w).out (f j) := by rw [congrFun w.property j,ha]
  let row (w : W) (i : Fin k) : Fin (m i) ↪ α :=
    ((ix i).toEmbedding.trans (Function.Embedding.subtype (fun j => f j=i))).trans (X w)
  have atrow (w : W) (i : Fin k) (j : Fin (m i)) : π (row w i j)=(q w).out i :=
    (atc w (ix i j).val).trans (congrArg (q w).out (ix i j).property)
  choose col hcol using palette
  let key (w : W) : O × ((i : Fin k)→Fin (u (m i))) :=
    (q w,fun i=>col ((q w).out i) (m i) ⟨row w i,atrow w i⟩)
  refine ⟨⟨key,?_⟩⟩
  intro x y he
  have eqQ : q x=q y := congrArg Prod.fst he
  let C (i : Fin k) : Set α := {v | π v=(q x).out i}
  have dis (i j : Fin k) (ne : i≠j) : Disjoint (C i) (C j) := by
    apply Set.disjoint_left.mpr
    intro z h1 h2
    exact ne ((q x).out.injective (h1.symm.trans h2))
  have inX (i) (j) : row x i j∈C i := atrow x i j
  have inY (i) (j) : row y i j∈C i := by change π _=(q x).out _; rw [eqQ]; exact atrow y i j
  have loc (i) : ExteriorTupleTypeEq G (C i) (row x i) (row y i) := by
    apply hcol _ _ (⟨row x i,inX i⟩ : PatchTuples (C i) (m i)) ⟨row y i,inY i⟩
    have cc := congrFun (congrArg Prod.snd he) i
    change col ((q x).out i) (m i) ⟨row x i,atrow x i⟩ = col ((q y).out i) (m i) ⟨row y i,atrow y i⟩ at cc
    have alignColour (c d : β) (cd : c=d) (v : Fin (m i) ↪ α)
        (hc : ∀j, π (v j)=c) (hd : ∀j, π (v j)=d) :
        col c (m i) ⟨v,hc⟩=col d (m i) ⟨v,hd⟩ := by cases cd; rfl
    exact cc.trans (alignColour _ _ (congrArg (fun o : O=>o.out i) eqQ.symm) (row y i) (atrow y i) (inY i))
  obtain ⟨g,hg,hm⟩ := assemble_tuple_types G C dis m (fun i=>(row x i : Fin (m i)→α)) (fun i=>(row y i : Fin (m i)→α)) inX inY loc
  have global (j : Fin n) : g (X x j)=X y j := by
    let v : {j' : Fin n // f j'=f j} := ⟨j,rfl⟩
    have H := hm (f j) ((ix (f j)).symm v)
    change g (X x ((ix _ ((ix _).symm v)).val))=X y ((ix _ ((ix _).symm v)).val) at H
    simpa only [Equiv.apply_symm_apply] using H
  have eqO : x.val.1=y.val.1 := by
    let t : G := (a y)⁻¹*⟨g,hg⟩*(a x)
    have h : t • x.val.1.out=y.val.1.out := by
      ext j
      change (a y).val.symm (g ((a x).val (x.val.1.out j)))=y.val.1.out j
      exact (congrArg (a y).val.symm (global j)).trans ((a y).val.symm_apply_apply _)
    have rel : Quotient.mk (MulAction.orbitRel G (Fin n ↪ α)) y.val.1.out = Quotient.mk _ x.val.1.out := Quotient.sound ⟨t,h⟩
    exact x.val.1.out_eq.symm.trans (rel.symm.trans y.val.1.out_eq)
  rcases x with ⟨⟨xo,xe⟩,xok⟩
  rcases y with ⟨⟨yo,ye⟩,yok⟩
  change xo=yo at eqO
  subst yo
  have equalNames : xe=ye := by
    apply Equiv.ext
    intro i
    obtain ⟨j,rfl⟩ := onto i
    apply Subtype.ext
    calc (xe (f j)).val = π (xo.out j) := by
           change namedLabel G π ⟨xo,xe⟩ (f j)=_
           rw [←congrFun xok j]; exact named_position G π ⟨xo,xe⟩ j
         _ = (ye (f j)).val := by
           change _=namedLabel G π ⟨xo,ye⟩ (f j)
           rw [←congrFun yok j]; exact (named_position G π ⟨xo,ye⟩ j).symm
  subst ye; rfl

#print axioms labelled_occupancy_fiber_embed
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:23:04Z
6c55f57060e2c97451900929202db795e764d40da5694cee6ad2b9e1bf75a58a  KiwiLean/R418/LabelledOccupancy.lean
'KiwiLean.R418.labelled_occupancy_fiber_embed' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:23:07Z
6c55f57060e2c97451900929202db795e764d40da5694cee6ad2b9e1bf75a58a  KiwiLean/R418/LabelledOccupancy.lean
78f3a9f18a3159a70428f366272a9691c8659abc88eff639c161afbcc32a8462  .lake/build/lib/lean/KiwiLean/R418/LabelledOccupancy.olean
```

## `KiwiLean/R418/LabelledPartitionCount.lean`

```lean
import KiwiLean.R418.LabelledOccupancy
import KiwiLean.R418.VariableBlockShapes

/-! Count the independent enumeration of occupied components exactly,
including k=0 and the empty tuple, and group by the actual assignment
of positions. This is the k! denominator, which cannot be discarded in
the entire quotient-series step. -/
namespace KiwiLean.R418
open Finset
variable {α β : Type*} (G : Subgroup (Equiv.Perm α)) (π : α→β)

abbrev OccupancyStratum (n k : ℕ) := {o : TupleOrbits G α n // (occupiedLabels π o.out).card=k}

private noncomputable def standardNames {n k : ℕ} (o : OccupancyStratum G π n k) : Fin k ≃ ↑(occupiedLabels π o.val.out) :=
  ((occupiedLabels π o.val.out).equivFinOfCardEq o.property).symm

private theorem occupancy_card_of_names {n k : ℕ} (o : TupleOrbits G α n) (e : Fin k ≃ ↑(occupiedLabels π o.out)) :
    (occupiedLabels π o.out).card=k := by
  simpa only [Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr e).symm

noncomputable def namesEquiv (n k : ℕ) : NamedOccupancy G π n k ≃ OccupancyStratum G π n k × Equiv.Perm (Fin k) where
  toFun w := let o : OccupancyStratum G π n k := ⟨w.1,occupancy_card_of_names G π w.1 w.2⟩
             (o,w.2.trans (standardNames G π o).symm)
  invFun v := ⟨v.1.val,v.2.trans (standardNames G π v.1)⟩
  left_inv := by
    rintro ⟨o,e⟩
    let p : OccupancyStratum G π n k := ⟨o,occupancy_card_of_names G π o e⟩
    apply congrArg (Sigma.mk o)
    exact Equiv.ext (fun i=>(standardNames G π p).apply_symm_apply (e i))
  right_inv := by
    rintro ⟨p,e⟩
    refine Prod.ext ?_ ?_
    · rfl
    · exact Equiv.ext (fun i=>(standardNames G π p).symm_apply_apply (e i))

lemma named_occupancy_card (n k : ℕ) : Nat.card (NamedOccupancy G π n k)=Nat.card (OccupancyStratum G π n k)*k.factorial := by
  simpa only [Nat.card_prod,Nat.card_eq_fintype_card (α:=Equiv.Perm (Fin _)),Fintype.card_perm,Fintype.card_fin] using Nat.card_congr (namesEquiv G π n k)

lemma positionLabel_surjective {n k : ℕ} (w : NamedOccupancy G π n k) : Function.Surjective (positionLabel G π w) := by
  classical
  intro i
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (show (w.2 i).val∈univ.image (π ∘ w.1.out) from (w.2 i).property)
  refine ⟨j,(namedLabel G π w).injective ?_⟩
  exact (named_position G π w j).trans hj

/-- The non-normalized coefficient estimate before grouping positions
by their block sizes. All functions enter, but non-onto maps correspond
to the empty fibre. No uniform upper bound was imposed on the number of
components themselves. -/
theorem labelled_partition_count (ρ : G →* Equiv.Perm β) (commute : ∀ (g : G) x, π (g.val x)=ρ g (π x))
    (u : ℕ → ℕ) (palette : ∀ (c : β) m, ∃ col : PatchTuples {x | π x=c} m → Fin (u m),
      ∀ x y, col x=col y → ExteriorTupleTypeEq G {x | π x=c} x.val y.val)
    (n k : ℕ) [Finite (TupleOrbits G α n)] [Finite (TupleOrbits ρ.range β k)] :
    Nat.card (OccupancyStratum G π n k)*k.factorial ≤ Nat.card (TupleOrbits ρ.range β k) *
      ∑ f : Fin n→Fin k, ∏ i,u (occupancyFiberSize f i) := by
  classical
  let : Fintype (TupleOrbits G α n) := Fintype.ofFinite _
  let W := NamedOccupancy G π n k
  let lab : W→(Fin n→Fin k) := positionLabel G π
  have split : Nat.card W=∑ f : Fin n→Fin k,Nat.card (NamedOccupancyFiber G π f) :=
    (Nat.card_congr (Equiv.sigmaFiberEquiv lab).symm).trans Nat.card_sigma
  rw [←named_occupancy_card,show Nat.card (NamedOccupancy G π n k)=_ from split,mul_sum]
  apply sum_le_sum
  intro f _
  by_cases onto : Function.Surjective f
  · obtain ⟨emb⟩ := labelled_occupancy_fiber_embed G π ρ commute u palette f onto
    have H := Nat.card_le_card_of_injective emb emb.injective
    simpa only [Nat.card_prod,Nat.card_pi,Nat.card_fin] using H
  · let : IsEmpty (NamedOccupancyFiber G π f) := ⟨fun w => onto (w.property ▸ positionLabel_surjective G π w.val)⟩
    simp

lemma tuple_orbits_sum_strata (n : ℕ) [Finite (TupleOrbits G α n)] :
    Nat.card (TupleOrbits G α n)=∑ j : Fin (n+1),Nat.card (OccupancyStratum G π n j.val) := by
  classical
  let s (o : TupleOrbits G α n) : Fin (n+1) := ⟨(occupiedLabels π o.out).card,Nat.lt_succ_of_le
    (Finset.card_image_le.trans (show (univ : Finset (Fin n)).card≤n by simp))⟩
  have conv (j : Fin (n+1)) : {o // s o=j} ≃ OccupancyStratum G π n j.val :=
    Equiv.subtypeEquivRight (fun _ => Fin.ext_iff)
  calc Nat.card (TupleOrbits G α n)=Nat.card (Σ j,{o // s o=j}) := Nat.card_congr (Equiv.sigmaFiberEquiv s).symm
       _ = ∑ j : Fin (n+1),Nat.card {o // s o=j} := Nat.card_sigma
       _ = _ := sum_congr rfl (fun j _=>Nat.card_congr (conv j))

#print axioms labelled_partition_count
#print axioms tuple_orbits_sum_strata
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:23:27Z
a5da60759b7e2bddc66b56669b2d7a1b56c1c3145d3b1ed9c471178eb9416fe5  KiwiLean/R418/LabelledPartitionCount.lean
'KiwiLean.R418.labelled_partition_count' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.tuple_orbits_sum_strata' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:23:30Z
a5da60759b7e2bddc66b56669b2d7a1b56c1c3145d3b1ed9c471178eb9416fe5  KiwiLean/R418/LabelledPartitionCount.lean
063a46cabd5582eff7b36c1c784a28f08189450704dafd7ba8dbc7cd1ac7395c  .lake/build/lib/lean/KiwiLean/R418/LabelledPartitionCount.olean
```

## `KiwiLean/R418/OccupancySeries.lean`

```lean
import KiwiLean.R418.LabelledPartitionCount
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Algebra.BigOperators.Fin

/-! Weighted enumeration for the labelled EGF. We sum over actual maps
from a set of n original positions to k slots. Their fibre factorials
cancel against the total n!, uniformly in unequal sizes and including
zero-sized slots. All rearrangements are Tonelli on nonnegative terms. -/
namespace KiwiLean.R418
open Finset
open scoped NNReal ENNReal

lemma occupancy_sizes_sum {n k : ℕ} (f : Fin n→Fin k) : ∑ i,occupancyFiberSize f i=n := by
  simpa only [Fintype.card_sigma,Fintype.card_fin,occupancyFiberSize] using (Fintype.card_congr (Equiv.sigmaFiberEquiv f))

abbrev PackedAssignments (k : ℕ) := (n : ℕ) × (Fin n → Fin k)
abbrev WeightedShapes (k : ℕ) := (L : Fin k→ℕ) × OccupancyShapes (∑ i,L i) L

def unpack {k : ℕ} (w : WeightedShapes k) : PackedAssignments k := ⟨∑ i,w.1 i,w.2.val⟩

noncomputable def unpackEquiv (k : ℕ) : WeightedShapes k ≃ PackedAssignments k := by
  apply Equiv.ofBijective unpack
  constructor
  · rintro ⟨L,p⟩ ⟨M,q⟩ h
    have deg (L : Fin k→ℕ) (p : OccupancyShapes (∑ i,L i) L) : occupancyFiberSize (unpack (k:=k) ⟨L,p⟩).2=L := funext p.property
    obtain rfl : L=M := (deg L p).symm.trans ((congrArg (fun w : PackedAssignments k=>occupancyFiberSize w.2) h).trans (deg M q))
    exact congrArg (Sigma.mk L) (Subtype.ext (sigma_mk_injective h))
  · rintro ⟨n,f⟩
    obtain ⟨L,hL⟩ : ∃ L : Fin k→ℕ, occupancyFiberSize f=L := ⟨_,rfl⟩
    have len : (∑ i,L i)=n := hL ▸ occupancy_sizes_sum f
    subst n
    exact ⟨⟨L,⟨f,congrFun hL⟩⟩,rfl⟩

/-- The nonnegative product formula on all finite labelled size lists. -/
lemma tsum_fin_words (b : ℕ→ℝ≥0∞) (k : ℕ) : (∑' t : Fin k→ℕ, ∏ i,b (t i))=(∑'j,b j)^k := by
  induction k with
  | zero => simp [tsum_fintype]
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1)=>ℕ)
    rw [←e.tsum_eq (fun t => ∏ i,b (t i)),ENNReal.tsum_prod']
    simp only [e,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,ENNReal.tsum_mul_left,ih,ENNReal.tsum_mul_right,pow_succ']

noncomputable def packedMass (b : ℕ→ℝ≥0) {k : ℕ} (w : PackedAssignments k) : ℝ≥0 :=
  (∏ i,((occupancyFiberSize w.2 i).factorial : ℝ≥0)*b (occupancyFiberSize w.2 i))/(w.1.factorial:ℝ≥0)

/-- This is the only combinatorial estimate needed when summing the
normalized labelled coefficient bounds over n. No extra k! is lost. -/
theorem packed_mass_upper (b : ℕ→ℝ≥0) (k : ℕ) :
    (∑' w : PackedAssignments k,(packedMass b w:ℝ≥0∞)) ≤ (∑' j,(b j:ℝ≥0∞))^k := by
  classical
  rw [← (unpackEquiv k).tsum_eq (fun w=>(packedMass b w:ℝ≥0∞)),ENNReal.tsum_sigma',←tsum_fin_words]
  apply ENNReal.tsum_le_tsum
  intro L
  let N := ∑ i,L i
  let S := OccupancyShapes N L
  let : Finite S := by dsimp only [S,OccupancyShapes]; infer_instance
  let : Fintype S := Fintype.ofFinite _
  let W : ℝ≥0 := (∏ i,(Nat.factorial (L i):ℝ≥0)*b (L i))/(N.factorial:ℝ≥0)
  have eval (p : S) : packedMass b (unpackEquiv k ⟨L,p⟩)=W := by
    change (∏ i,((occupancyFiberSize p.val i).factorial:ℝ≥0)*b (occupancyFiberSize p.val i))/(N.factorial:ℝ≥0)=W
    have sz : occupancyFiberSize p.val=L := funext p.property
    rw [sz]
  have aux : (Nat.card S:ℝ≥0)*W ≤ ∏ i,b (L i) := by
    have hpos : (0:ℝ≥0)<N.factorial := by exact_mod_cast N.factorial_pos
    have fac : (Nat.card S : ℝ≥0)*(∏i,(L i).factorial : ℕ)≤N.factorial := by exact_mod_cast OccupancyShapes.card_mul_fiber_factorials_le N L rfl
    dsimp only [W]; rw [←mul_div_assoc,Finset.prod_mul_distrib]
    apply (div_le_iff₀ hpos).mpr
    rw [←mul_assoc,mul_comm (∏i,b (L i))]
    exact mul_le_mul_of_nonneg_right (by simpa only [Nat.cast_prod] using fac) (by positivity)
  simp_rw [eval]
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  simpa only [Nat.card_eq_fintype_card,ENNReal.coe_mul,ENNReal.coe_natCast,ENNReal.ofNNReal_finsetProd] using (ENNReal.coe_le_coe.mpr aux)

#print axioms packed_mass_upper
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:24:04Z
39214962df4c74110b7dc60088f9448b709688facdbeea83800c6775b01a42c9  KiwiLean/R418/OccupancySeries.lean
'KiwiLean.R418.packed_mass_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:24:07Z
39214962df4c74110b7dc60088f9448b709688facdbeea83800c6775b01a42c9  KiwiLean/R418/OccupancySeries.lean
568df4fbba8a07b40fc58d6fef729960c1c9c77215ededefde83f5ecb925955c  .lake/build/lib/lean/KiwiLean/R418/OccupancySeries.olean
```

## `KiwiLean/R418/ComponentHalfGraphs.lean`

```lean
import KiwiLean.R418.BinaryShattering
import KiwiLean.R418.ComponentAction
import KiwiLean.R418.NamedTupleDenseStretch
import Mathlib.Data.Rat.Denumerable

/-! A stronger quotient exclusion that does not need Simon's theorem about a
parameter-defined binary *self-order*. A half-graph with a singleton on just one side
already shatters finite sets in the quotient. Use only a free finite permutation of each
lifted transversal and the one middle cut in a double-length list. -/
namespace KiwiLean.R418
open Filter
open scoped ENNReal
variable {α β : Type*}

private def cuts {k n : ℕ} (R : (Fin k→β)→β→Prop) (s : Fin n→β) :=
  ∀ c : Fin n,∃ x : Fin k→β,∀j,R x (s j) ↔ j<c

private theorem cuts_transport {H : Subgroup (Equiv.Perm β)} {k n : ℕ} (R : (Fin k→β)→β→Prop)
    (inv : ∀(g:H) (b : Fin k→β) y,R (g.val ∘ b) (g.val y) ↔ R b y)
    {s t : Fin n→β} (h : H) (align : ∀j,h.val (s j)=t j) (ok : cuts R s) : cuts R t := by
  intro c; obtain ⟨x,yes⟩ := ok c
  exact ⟨h.val ∘ x,fun j=> (align j) ▸ ((inv h x (s j)).trans (yes j))⟩

private theorem cuts_distinct {k n : ℕ} {R : (Fin k→β)→β→Prop} {s : Fin n→β} (ok : cuts R s) : Function.Injective s := by
  intro i j eq
  have no (u v : Fin n) (lt : u<v) (e : s u=s v) : False := by
    obtain ⟨x,yes⟩ := ok v; exact ((yes v).not.mpr (lt_irrefl _)) (e ▸ (yes u).mpr lt)
  exact le_antisymm (le_of_not_gt (fun h=>no j i h eq.symm)) (le_of_not_gt (fun h=>no i j h eq))

/-- The order-property test here is weaker than a definable self-order:
the cut markers have arbitrary fixed tuple width, may repeat, and are not required to
belong to the sequence of singleton object variables. Parameters can be folded into them. -/
def SingletonHalfGraphs (Q : Subgroup (Equiv.Perm β)) {k : ℕ}
    (ψ : (actionLanguage Q).Formula (Fin 0 ⊕ Fin k ⊕ Fin 1)) : Prop :=
  ∀n,∃s : Fin n→β,cuts (fun x y=>ψ.Realize (Sum.elim Fin.elim0 (Sum.elim x (fun _=>y)))) s

theorem component_halfgraphs_shatter [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n))
    (Q : Subgroup (Equiv.Perm (GenuineComponents G ℚ))) (contains : (componentAction G ℚ).range ≤ Q)
    {k : ℕ} (ψ : (actionLanguage Q).Formula (Fin 0 ⊕ Fin k ⊕ Fin 1)) (half : SingletonHalfGraphs Q ψ) :
    ShatteredInAction Q ψ := by
  classical
  let β := GenuineComponents G ℚ
  let π := componentOf G ℚ
  let lift (g : G) : Q := ⟨componentPermutation G ℚ g,contains ⟨g,rfl⟩⟩
  let R (x : Fin k→β) (y : β) := ψ.Realize (Sum.elim Fin.elim0 (Sum.elim x (fun _=>y)))
  have inv (g : Q) (x) (y) : R (g.val ∘ x) (g.val y) ↔ R x y := by
    let v := Sum.elim (Fin.elim0 : Fin 0→β) (Sum.elim x (fun _:Fin 1=>y))
    have e : (actionLanguageEquiv Q g) ∘ v=Sum.elim Fin.elim0 (Sum.elim (g.val∘x) (fun _=>g.val y)) := by
      funext a; rcases a with t|t|t; exact Fin.elim0 t; rfl; rfl
    have H := FirstOrder.Language.StrongHomClass.realize_formula (actionLanguageEquiv Q g) ψ (v:=v)
    rw [e] at H; exact H
  let P (n : ℕ) (s : Fin n→Fin 1→α) := cuts R (fun j=>π (s j 0))
  obtain ⟨v,ind,all⟩ := hereditary_tuple_row_em G oligo ∅ 1 P (by
    intro n a b g _ mv
    have move (i : Fin n) : (lift g).val (π (a i 0))=π (b i 0) := congrArg π (mv i 0)
    exact ⟨cuts_transport R inv (lift g) move,cuts_transport R inv (lift g)⁻¹ (fun i=>((lift g).val.symm_apply_eq).mpr (move i).symm)⟩) (by
    intro n m a e ok c; obtain ⟨x,hx⟩ := ok (e c); exact ⟨x,fun j=>(hx (e j)).trans e.lt_iff_lt⟩) (by
    intro n; obtain ⟨s,hs⟩ := half n; refine ⟨fun i _ => (s i).out,?_⟩
    change cuts R (fun j=>π (s j).out)
    have eq : (fun j=>π (s j).out)=s := funext (fun j=>(s j).out_eq)
    rw [eq]; exact hs)
  let I (i : ℤ) := v i 0
  have iind : OrbitIndiscernibleOn G I Set.univ ∅ := by
    intro n p q _ _; obtain ⟨g,hg,hm⟩ := ind n p q
    exact ⟨g.val,g.property,hg,fun i=>hm i 0⟩
  obtain ⟨J,ji,copy⟩ := dense_copy_of_orbit_indiscernible G ∅ oligo I iind
  have jc (n) (f : Fin n ↪o ℚ) : cuts R (π∘J∘f) := by
    let e := (nonempty_orderEmbedding_of_finite_infinite (Fin n) ℤ).some
    obtain ⟨g,hg,_,hm⟩ := (copy n f e).symm
    exact cuts_transport R inv (lift ⟨g,hg⟩) (fun j=>congrArg π (hm j)) (all n e)
  have distinct : Function.Injective (π∘J) := by
    intro a b eq
    have no (a b : ℚ) (lt : a<b) (e : π (J a)=π (J b)) : False := by
      let row : Fin 2 → ℚ := Fin.cases a (fun _=>b)
      let emb : Fin 2↪oℚ := .ofStrictMono row (Fin.strictMono_iff_lt_succ.mpr (fun j=>by fin_cases j; exact lt))
      exact (by decide : (0:Fin 2)≠1) (cuts_distinct (jc 2 emb) e)
    exact le_antisymm (le_of_not_gt (fun h=>no b a h eq.symm)) (le_of_not_gt (fun h=>no a b h eq))
  let jj : ℚ↪α := ⟨J,fun _ _ h=>distinct (congrArg π h)⟩
  have free := freely_reorders_component_transversal jj ji (fun i j ne conn=>ne (distinct (Quotient.sound conn)))
  intro m
  let N := m+m+1
  let f := (nonempty_orderEmbedding_of_finite_infinite (Fin N) ℚ).some
  let base (i : Fin m) : Fin N := ⟨i.val,by dsimp [N]; omega⟩
  let mid : Fin N := ⟨m,by dsimp [N]; omega⟩
  refine ⟨Fin.elim0,fun j _=>π (J (f (base j))),?_⟩
  intro bits
  let sel (i : Fin m) : Fin N := ⟨if bits i=true then i.val else m+i.val,by split <;> dsimp [N] <;> omega⟩
  have inj : Function.Injective sel := by
    intro i j h; apply Fin.ext; have H := congrArg Fin.val h
    change (if bits i=true then i.val else m+i.val)=(if bits j=true then j.val else m+j.val) at H
    split at H <;> split at H <;> omega
  have baseInj : Function.Injective base := by
    intro i j h; exact Fin.ext (congrArg (fun x : Fin N => x.val) h)
  obtain ⟨σ,hs⟩ := Equiv.Perm.exists_extending_pair base sel baseInj inj
  obtain ⟨g,hg,_,gm⟩ := free N f σ
  let h := lift ⟨g,hg⟩
  obtain ⟨x,hx⟩ := jc N f mid
  let answer := h.val.symm ∘ x
  have e : h.val ∘ answer=x := funext (fun i=> h.val.apply_symm_apply _)
  refine ⟨answer,?_⟩
  intro j
  have moved : h.val (π (J (f (base j))))=π (J (f (sel j))) := (congrArg π (gm (base j))).trans (congrArg (π∘J∘f) (hs j))
  have ev := inv h answer (π (J (f (base j)))); rw [e,moved] at ev
  change R answer (π (J (f (base j)))) ↔ bits j=true
  apply ev.symm.trans ((hx (sel j)).trans ?_)
  change (if bits j=true then j.val else m+j.val)<m ↔ bits j=true
  split <;> rename_i eq
  · exact iff_of_true j.isLt eq
  · exact iff_of_false (by omega) eq

#print axioms component_halfgraphs_shatter
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:23:10Z
52b4c383b122007fc1b891a22a456cfe2831af0d234768d02b4ccf56d2897aaf  KiwiLean/R418/ComponentHalfGraphs.lean
'KiwiLean.R418.component_halfgraphs_shatter' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:23:13Z
52b4c383b122007fc1b891a22a456cfe2831af0d234768d02b4ccf56d2897aaf  KiwiLean/R418/ComponentHalfGraphs.lean
b4c77973f768b7cd7f3a803bb17e5cf2c49eb5f90f598e057164019a0483ba17  .lake/build/lib/lean/KiwiLean/R418/ComponentHalfGraphs.olean
```

## `KiwiLean/R418/CanonicalAutomorphisms.lean`

```lean
import KiwiLean.R418.CanonicalOrbitTypes
import KiwiLean.R418.PointwisePermutationClosure

/-! The automorphisms of the true first-order orbit language are exactly the pointwise
closure of the group, for any degree. In particular a finite-agreement-closed group is
literally the full automorphism group of the structure to which the classification applies. -/
namespace KiwiLean.R418
open Finset FirstOrder FirstOrder.Language
open scoped FirstOrder
variable {α : Type*}

theorem closure_iff_canonical_automorphism (G : Subgroup (_root_.Equiv.Perm α)) (g : _root_.Equiv.Perm α) :
    g∈finiteAgreementClosure G ↔ ∃ e : α ≃[actionLanguage G] α, e.toEquiv=g := by
  classical
  constructor
  · intro approx
    have rel {n} (x : Fin n→α) : orbitName G (g ∘ x)=orbitName G x := by
      obtain ⟨h,hh,move⟩ := approx (univ.image x)
      exact (Quotient.sound (show MatchOrbit G ∅ x (g∘x) from
        ⟨h,hh,by simp,fun i=>move _ (mem_image_of_mem x (mem_univ i))⟩)).symm
    exact ⟨{ toEquiv := g
             map_fun' := by intro n f; exact nomatch f
             map_rel' := by intro n r x; change orbitName G (g∘x)=r ↔ orbitName G x=r; rw [rel] },rfl⟩
  · rintro ⟨e,rfl⟩ S
    let f := (Fintype.equivFin S).symm
    let x (i : Fin (Fintype.card S)) := (f i).val
    have h := e.map_rel' (orbitName G x) x
    change orbitName G (e∘x)=orbitName G x ↔ _ at h
    obtain ⟨g,hg,_,mx⟩ := Quotient.exact (h.mpr rfl).symm
    refine ⟨g,hg,fun z hz=>?_⟩
    have atz := mx (f.symm ⟨z,hz⟩)
    change g z=e z
    simpa only [x,Function.comp_apply,f.apply_symm_apply] using atz

#print axioms closure_iff_canonical_automorphism
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:23:13Z
bb274175533908653101feb57e4b790a8c334fe7a388020f446b187a3788818a  KiwiLean/R418/CanonicalAutomorphisms.lean
'KiwiLean.R418.closure_iff_canonical_automorphism' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:23:16Z
bb274175533908653101feb57e4b790a8c334fe7a388020f446b187a3788818a  KiwiLean/R418/CanonicalAutomorphisms.lean
e8eec4b7cf49bf7fc59dcb1cddb94f23070c53f412807520bed90f2c0ba0c169  .lake/build/lib/lean/KiwiLean/R418/CanonicalAutomorphisms.olean
```

## `KiwiLean/R418/CanonicalFiniteTypes.lean`

```lean
import KiwiLean.R418.FiniteInvariantFormulas
import Mathlib.ModelTheory.Types

/-! A finite arity in every model of the genuine canonical complete theory is covered by
finitely many orbit atoms from the original action. Each one decides the complete type,
not just the atomic diagram in the original model. This supplies the finite-type input
of the usual countable-categoricity criterion without assuming saturation of the action. -/
namespace KiwiLean.R418
open FirstOrder FirstOrder.Language FirstOrder.Language.Theory
open scoped FirstOrder
variable {α M N : Type*} {L : Language} [L.Structure M] [L.Structure N]

private theorem realizes_universal_closure {τ : Type*} [Finite τ] (φ : L.Formula τ) (D : Type*) [L.Structure D] :
    D ⊨ ((φ.relabel (Sum.inr : τ→Empty⊕τ)).iAlls τ : L.Sentence) ↔ ∀ b : τ→D,φ.Realize b := by
  simp only [Sentence.Realize,Formula.realize_iAlls,Formula.realize_relabel,Sum.elim_comp_inr]

private theorem realize_universal_transfer {τ : Type*} [Finite τ] [N ⊨ L.completeTheory M]
    (φ : L.Formula τ) (h : ∀ a : τ→M,φ.Realize a) : ∀ b : τ→N, φ.Realize b := by
  let ψ : L.Sentence := (φ.relabel (Sum.inr : τ→Empty⊕τ)).iAlls τ
  exact (realizes_universal_closure φ N).mp ((realize_iff_of_model_completeTheory M N ψ).mpr ((realizes_universal_closure φ M).mpr h))

variable (G : Subgroup (_root_.Equiv.Perm α))

/-- A single named orbit decides the whole type in every elementary equivalent model. -/
theorem canonical_orbit_atom_isolates (τ : Type*) [Fintype τ]
    (N : Type*) [(actionLanguage G).Structure N] [N ⊨ (actionLanguage G).completeTheory α]
    (o : Quotient (actionTupleSetoid G τ)) (b : τ→N) (atO : (orbitAtom G o.out).Realize b) :
    ∀ φ : (actionLanguage G).Formula τ,φ.Realize b ↔ φ.Realize o.out := by
  classical
  have forces (φ : (actionLanguage G).Formula τ) (ok : φ.Realize o.out) : φ.Realize b := by
    have onA (v : τ→α) : ((orbitAtom G o.out).imp φ).Realize v := Formula.realize_imp.mpr (fun hm=>((same_formulas_iff_match G _ _).mpr ((realize_orbitAtom G _ _).mp hm) φ).mp ok)
    exact Formula.realize_imp.mp (realize_universal_transfer (M:=α) (N:=N) _ onA b) atO
  intro φ
  refine ⟨?_,forces φ⟩
  intro yes
  by_contra no
  exact (Formula.realize_not.mp (forces φ.not (Formula.realize_not.mpr no))) yes

/-- The same finite tuple partition, not a different partition in each model.
An original orbit atom already decides every formula in *all* models of the theory. -/
theorem canonical_model_tuple_type [Infinite α] (oligo : ∀n,Finite (TupleOrbits G α n))
    (τ : Type*) [Fintype τ] (N : Type*) [(actionLanguage G).Structure N]
    [N ⊨ (actionLanguage G).completeTheory α] (b : τ→N) :
    ∃ o : Quotient (actionTupleSetoid G τ), ∀φ : (actionLanguage G).Formula τ, φ.Realize b ↔ φ.Realize o.out := by
  classical
  let O := Quotient (actionTupleSetoid G τ)
  let : Finite O := finite_assignment_orbits G τ (oligo _)
  let atom (o : O) := orbitAtom G o.out
  let all := Formula.iSup atom
  have covers (v : τ→α) : all.Realize v := by
    let o : O := Quotient.mk _ v
    exact Formula.realize_iSup.mpr ⟨o,(realize_orbitAtom G _ _).mpr (Quotient.exact (show Quotient.mk (actionTupleSetoid G τ) o.out=Quotient.mk _ v from o.out_eq))⟩
  obtain ⟨o,atO⟩ := Formula.realize_iSup.mp (realize_universal_transfer (M:=α) (N:=N) all covers b)
  refine ⟨o,?_⟩
  exact canonical_orbit_atom_isolates G τ N o b atO

/-- Every finite-arity complete type in mathlib's actual type space is represented
by a tuple from the original action. In particular there are genuinely finitely many. -/
theorem finite_canonical_complete_types [Infinite α] (oligo : ∀n,Finite (TupleOrbits G α n)) (τ : Type*) [Fintype τ] :
    Finite (((actionLanguage G).completeTheory α).CompleteType τ) := by
  classical
  let O := Quotient (actionTupleSetoid G τ)
  let T := (actionLanguage G).completeTheory α
  let : Finite O := finite_assignment_orbits G τ (oligo _)
  apply Finite.of_surjective (fun o : O=>T.typeOf o.out)
  intro p
  obtain ⟨D,v,rv⟩ := Theory.exists_modelType_is_realized_in T p
  obtain ⟨o,eq⟩ := canonical_model_tuple_type G oligo τ D v
  refine ⟨o,?_⟩
  rw [←rv]
  exact SetLike.ext (fun φ=>by simp only [CompleteType.mem_typeOf]; exact (eq _).symm)

#print axioms canonical_model_tuple_type
#print axioms finite_canonical_complete_types
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:23:57Z
5b8c7a84ced4920c00964a23719aec4f8e992469dd252f7c58c089284ee87ddc  KiwiLean/R418/CanonicalFiniteTypes.lean
'KiwiLean.R418.canonical_model_tuple_type' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.finite_canonical_complete_types' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:23:59Z
5b8c7a84ced4920c00964a23719aec4f8e992469dd252f7c58c089284ee87ddc  KiwiLean/R418/CanonicalFiniteTypes.lean
d4ec6b3352f935e370934d164c054a7845b0e418d7177759be51b8c499124c44  .lake/build/lib/lean/KiwiLean/R418/CanonicalFiniteTypes.olean
```

## Manifest

```json
[
  {
    "path": "KiwiLean/R418/VariableBlockShapes.lean",
    "source_sha256": "bec1385f7b6e6da2f5e517d9780f44cc45f8a5ac9ee4581f01d89dee3859a45d",
    "olean_sha256": "7a31e260631639f719fd12e2c1a3c87e35941ae1d370c0b7888a2d858cbe3f13",
    "axioms": {
      "KiwiLean.R418.OccupancyShapes.card_mul_fiber_factorials_le": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/LabelledOccupancy.lean",
    "source_sha256": "6c55f57060e2c97451900929202db795e764d40da5694cee6ad2b9e1bf75a58a",
    "olean_sha256": "78f3a9f18a3159a70428f366272a9691c8659abc88eff639c161afbcc32a8462",
    "axioms": {
      "KiwiLean.R418.labelled_occupancy_fiber_embed": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/LabelledPartitionCount.lean",
    "source_sha256": "a5da60759b7e2bddc66b56669b2d7a1b56c1c3145d3b1ed9c471178eb9416fe5",
    "olean_sha256": "063a46cabd5582eff7b36c1c784a28f08189450704dafd7ba8dbc7cd1ac7395c",
    "axioms": {
      "KiwiLean.R418.labelled_partition_count": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.tuple_orbits_sum_strata": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/OccupancySeries.lean",
    "source_sha256": "39214962df4c74110b7dc60088f9448b709688facdbeea83800c6775b01a42c9",
    "olean_sha256": "568df4fbba8a07b40fc58d6fef729960c1c9c77215ededefde83f5ecb925955c",
    "axioms": {
      "KiwiLean.R418.packed_mass_upper": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/ComponentHalfGraphs.lean",
    "source_sha256": "52b4c383b122007fc1b891a22a456cfe2831af0d234768d02b4ccf56d2897aaf",
    "olean_sha256": "b4c77973f768b7cd7f3a803bb17e5cf2c49eb5f90f598e057164019a0483ba17",
    "axioms": {
      "KiwiLean.R418.component_halfgraphs_shatter": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/CanonicalAutomorphisms.lean",
    "source_sha256": "bb274175533908653101feb57e4b790a8c334fe7a388020f446b187a3788818a",
    "olean_sha256": "e8eec4b7cf49bf7fc59dcb1cddb94f23070c53f412807520bed90f2c0ba0c169",
    "axioms": {
      "KiwiLean.R418.closure_iff_canonical_automorphism": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/CanonicalFiniteTypes.lean",
    "source_sha256": "5b8c7a84ced4920c00964a23719aec4f8e992469dd252f7c58c089284ee87ddc",
    "olean_sha256": "d4ec6b3352f935e370934d164c054a7845b0e418d7177759be51b8c499124c44",
    "axioms": {
      "KiwiLean.R418.canonical_model_tuple_type": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.finite_canonical_complete_types": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  }
]
```

