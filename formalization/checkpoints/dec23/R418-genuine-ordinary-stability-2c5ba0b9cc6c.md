# R418: full ordinary stability and no coding in every model of the genuine finite-rate component quotient theory

Strict intermediate results for R418. These do not assert either complete Cameron root limit. Restore each fenced source to the indicated `formalization/`-relative path with its final newline. The logs are produced by Lean v4.35.0 using `-j1 -DwarningAsError=true --error=hasSorry` and record the exact `.lean` and `.olean` SHA-256. The given files use the existing pinned project imports.

## `KiwiLean/R418/UnaryCutBank.lean`

```lean
import KiwiLean.R418.TwoBank
import KiwiLean.R418.RobustCut
import KiwiLean.R418.MutualCutBridge
import Mathlib.Order.Interval.Finset.Fin

/-! Read any persistent change over a real parameter as arbitrarily large uniform
half-graphs: choose two fixed groups of pads and replace just one position of an
increasing word. The code only uses index order and genuine group transports. -/
namespace KiwiLean.R418
open Finset
variable {ι : Type*} [LinearOrder ι]

namespace UnaryCutBank
/-- The selected word, with `r` initial low pads and `n-r-1` final high pads. -/
def window {n : ℕ} (r : Fin n) (m : ℕ) (j : Fin m) : Fin n ↪o Fin (n+m+n) := by
  let idx (l : Fin n) : Fin (n+m+n) :=
    ⟨if l.val < r.val then l.val else if l.val=r.val then n+j.val else n+m+l.val,by split <;> (try split) <;> omega⟩
  refine .ofStrictMono idx ?_
  intro x y h
  have xy : x.val<y.val := h
  change (if x.val < r.val then x.val else if x.val=r.val then n+j.val else n+m+x.val)<
    (if y.val < r.val then y.val else if y.val=r.val then n+j.val else n+m+y.val)
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

private theorem index_low {n m : ℕ} (r:Fin n) (i j:Fin m) (l:Fin n) :
    (window r m j l).val<n+i.val+1 ↔ if j ≤ i then l ≤ r else l < r := by
  change (if l.val < r.val then l.val else if l.val=r.val then n+j.val else n+m+l.val)<n+i.val+1 ↔ _
  split_ifs <;> omega

/-- One complete bank per proposed cut. The resulting selected word has exactly `r`
left indices above the switch and `r+1` below it, all inside the prescribed sides. -/
theorem window_counts {n m : ℕ} (r:Fin n) (i j:Fin m) (L R:Set ι) (ds:Disjoint L R)
    (a b:Fin (n+m+n)↪oι) (sep:∀x y,a x<b y) (ha:∀x,a x∈L) (hb:∀x,b x∈R) :
    let p := (window r m j).trans (bankList a b sep (n+i.val+1))
    (∀l,p l∈L∪R) ∧ leftCount L p=if j ≤ i then r.val+1 else r.val := by
  classical
  let p := (window r m j).trans (bankList a b sep (n+i.val+1))
  have eval (l : Fin n) : p l=if (window r m j l).val<n+i.val+1 then a (window r m j l) else b (window r m j l) := rfl
  refine ⟨fun l=>?_,?_⟩
  · change p l∈L∪R
    rw [eval]; split <;> first | exact Or.inl (ha _) | exact Or.inr (hb _)
  · have side (l:Fin n) : p l∈L ↔ (if j ≤ i then l ≤ r else l < r) := by
      rw [eval,←index_low]
      split <;> rename_i z
      · exact iff_of_true (ha _) z
      · exact iff_of_false (fun h=>Set.disjoint_left.mp ds h (hb _)) z
    change leftCount L p=_
    rw [←card_leftSlots]
    by_cases h : j ≤ i
    · have eq : leftSlots L p=Iic r := by ext l; rw [mem_leftSlots,side,ite_eq_left h,mem_Iic]
      rw [eq,Fin.card_Iic,ite_eq_left h]
    · have eq : leftSlots L p=Iio r := by ext l; rw [mem_leftSlots,side,ite_eq_right h,mem_Iio]
      rw [eq,Fin.card_Iio,ite_eq_right h]

#print axioms window_counts
end UnaryCutBank
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:43:59Z
754ee517673db7979186c1af7818cda4a9669aeda725e292fa2edd2b8dd91109  KiwiLean/R418/UnaryCutBank.lean
'KiwiLean.R418.UnaryCutBank.window_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:44:06Z
754ee517673db7979186c1af7818cda4a9669aeda725e292fa2edd2b8dd91109  KiwiLean/R418/UnaryCutBank.lean
7db3eb52d87fd3642b50c817f1895a8ca85cd6354cc853f5f7cd34e5e9ab9ccc  .lake/build/lib/lean/KiwiLean/R418/UnaryCutBank.olean
```

## `KiwiLean/R418/UnaryCutCoordinates.lean`

```lean
import KiwiLean.R418.CanonicalOrbitTypes
import KiwiLean.R418.SingletonCut

/-! Read a single actual scalar and a finite tuple-array together with named constants in
one fixed finite-arity canonical atom. Its truth is exactly transport by the *real* group,
not transport in the ambient sort of tuple symbols. -/
namespace KiwiLean.R418
open Finset
variable {α ι : Type*}
namespace UnaryCutCoordinates
abbrev Addresses (D : Finset α) (n w : ℕ) := Fin D.card ⊕ (Fin n × Fin w)
abbrev Width (D : Finset α) (n w : ℕ) := Fintype.card (Addresses D n w)

noncomputable def mark {n w : ℕ} (D : Finset α) (I : ι→Fin w→α) (p : Fin n→ι) : Fin (Width D n w)→α :=
  Sum.elim (fun t=>(D.equivFinOfCardEq rfl).symm t |>.val) (fun jl=>I (p jl.1) jl.2) ∘ (Fintype.equivFin (Addresses D n w)).symm

def word {k : ℕ} (y:α) (p:Fin k→α) : Fin 0 ⊕ Fin k ⊕ Fin 1→α :=
  Sum.elim Fin.elim0 (Sum.elim p (fun _=>y))

/-- The selected word, permanent parameters, and scalar are matched simultaneously. -/
theorem match_word (G : Subgroup (Equiv.Perm α)) {n w:ℕ} (D:Finset α) (I:ι→Fin w→α)
    (x z:α) (p q:Fin n→ι) :
    MatchOrbit G ∅ (word x (mark D I p)) (word z (mark D I q)) ↔
    ∃g:G,g.val x=z ∧ (∀a∈D,g.val a=a) ∧ ∀j l,g.val (I (p j) l)=I (q j) l := by
  let e := Fintype.equivFin (Addresses D n w)
  let d := D.equivFinOfCardEq rfl
  have low (p:Fin n→ι) (s:Fin D.card) : mark D I p (e (Sum.inl s))=(d.symm s).val := by
    change (Sum.elim _ _ (e.symm (e (Sum.inl s))))=_
    rw [e.symm_apply_apply]; rfl
  have high (p:Fin n→ι) (j:Fin n) (l:Fin w) : mark D I p (e (Sum.inr (j,l)))=I (p j) l := by
    change (Sum.elim _ _ (e.symm (e (Sum.inr (j,l)))))=_
    rw [e.symm_apply_apply]; rfl
  constructor
  · rintro ⟨g,hg,_,hm⟩
    refine ⟨⟨g,hg⟩,hm (Sum.inr (Sum.inr 0)),?_,?_⟩
    · intro a ha
      let a' : D := ⟨a,ha⟩
      have H := hm (Sum.inr (Sum.inl (e (Sum.inl (d a')))))
      change g (mark D I p (e (Sum.inl (d a'))))=mark D I q (e (Sum.inl (d a'))) at H
      rw [low,low,d.symm_apply_apply] at H; exact H
    · intro j l
      have H := hm (Sum.inr (Sum.inl (e (Sum.inr (j,l)))))
      change g (mark D I p (e (Sum.inr (j,l))))=mark D I q (e (Sum.inr (j,l))) at H
      rwa [high,high] at H
  · rintro ⟨g,gx,gd,gm⟩
    refine ⟨g.val,g.property,by simp,?_⟩
    rintro (t|s|t)
    · exact Fin.elim0 t
    · change g.val (mark D I p s)=mark D I q s
      obtain ⟨b,rfl⟩ := e.surjective s
      rcases b with d'|⟨j,l⟩
      · rw [low,low]; exact gd _ (d.symm d').property
      · rw [high,high]; exact gm j l
    · exact gx

theorem match_named (G : Subgroup (Equiv.Perm α)) {n w:ℕ} (D:Finset α) (I:ι→Fin w→α)
    (y:α) (p q:Fin n→ι) :
    MatchOrbit (pointTupleAction G D w) {Sum.inl y} (fun j=>Sum.inr (I (p j))) (fun j=>Sum.inr (I (q j))) ↔
    MatchOrbit G ∅ (word y (mark D I p)) (word y (mark D I q)) := by
  rw [match_word]; constructor
  · rintro ⟨_,⟨g,⟨hg,fix⟩,rfl⟩,fy,move⟩
    exact ⟨⟨g,hg⟩,Sum.inl_injective (fy (.inl y) (mem_singleton_self _)),fix,fun j l=>congrFun (Sum.inr_injective (move j)) l⟩
  · rintro ⟨g,gy,gd,gm⟩
    refine ⟨pointTuplePerm w g.val,⟨g.val,⟨g.property,gd⟩,rfl⟩,?_,fun j=>congrArg Sum.inr (funext (gm j))⟩
    intro z hz; rw [mem_singleton.mp hz]; exact congrArg Sum.inl gy

#print axioms match_named
end UnaryCutCoordinates
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:42:56Z
b7b3130849be0b3424c4fe94090be2e21a266cdeb70c62e2fe4bc35d9447871b  KiwiLean/R418/UnaryCutCoordinates.lean
'KiwiLean.R418.UnaryCutCoordinates.match_named' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:43:01Z
b7b3130849be0b3424c4fe94090be2e21a266cdeb70c62e2fe4bc35d9447871b  KiwiLean/R418/UnaryCutCoordinates.lean
257d54287a0015be68ec8935a2b844ec535f42ac74d20f25b955d6dd090242ce  .lake/build/lib/lean/KiwiLean/R418/UnaryCutCoordinates.olean
```

## `KiwiLean/R418/TupleUnaryCut.lean`

```lean
import KiwiLean.R418.UnaryCutCoordinates
import KiwiLean.R418.UnaryCutBank
import KiwiLean.R418.NamedTupleDenseStretch
import KiwiLean.R418.ComponentHalfGraphs

/-! A direct ordinary-stability argument on actual groups. If an arbitrary finite-width
indiscernible row (over arbitrary finite named parameters) changes type after naming one
real singleton at a persistent cut, that change itself constructs a finite-arity canonical
formula with arbitrarily large singleton-vs-tuple halfgraphs. At finite normalized lower
rate, in their absence each real parameter costs at most one row exception. -/
namespace KiwiLean.R418
open Filter Finset UnaryCutCoordinates UnaryCutBank
variable {α ι : Type*} [LinearOrder ι] [NoMinOrder ι] [NoMaxOrder ι] [Infinite ι]

omit [NoMinOrder ι] [NoMaxOrder ι] [Infinite ι] in
private theorem sides_of_failure {γ : Type*} {H : Subgroup (Equiv.Perm γ)} {J : ι→γ} {v:γ}
    (C : SplitProfile H J v) (bad : ¬OrbitIndiscernibleOn H J (C.L∪C.R) {v}) : C.L.Nonempty ∧ C.R.Nonempty := by
  classical
  constructor
  · by_contra no; apply bad; intro n p q hp hq; apply C.same _ _ _ hp hq
    have E := Set.not_nonempty_iff_eq_empty.mp no; simp [leftCount,E]
  · by_contra no; apply bad; intro n p q hp hq; apply C.same _ _ _ hp hq
    have size (f : Fin n↪oι) (h:∀j,f j∈C.L∪C.R) : leftCount C.L f=n := by
      have sub (x:ι) (hx:x∈indexBlock f) : x∈C.L := by
        obtain ⟨j,_,rfl⟩ := mem_map.mp hx; exact (h j).resolve_right (fun hr=>no ⟨_,hr⟩)
      rw [leftCount,filter_true_of_mem sub,indexBlock_card]
    rw [size p hp,size q hq]

/-- The order on the whole tuple row was indiscernible over D, not assumed free.
Fix the left side of the distinguishing adjacent counts for one canonical orbit atom.
A transport of the entire bank changes the named scalar, and preserves the parameters. -/
theorem tuple_cut_yields_singleton_halfgraphs (G : Subgroup (Equiv.Perm α)) (D:Finset α)
    {w:ℕ} (I:ι→Fin w→α) (ind:TupleRowIndiscernible G D I) (y:α)
    (C : SplitProfile (pointTupleAction G D w) (fun j=>Sum.inr (I j)) (Sum.inl y))
    (bad : ¬OrbitIndiscernibleOn (pointTupleAction G D w) (fun j=>Sum.inr (I j)) (C.L ∪ C.R) {Sum.inl y}) :
    ∃ (k : ℕ) (ψ : (actionLanguage G).Formula (Fin 0 ⊕ Fin k ⊕ Fin 1)),SingletonHalfGraphs G ψ := by
  classical
  let H := pointTupleAction G D w
  let K (j:ι) : PointTupleSort α w := Sum.inr (I j)
  let J := C.L ∪ C.R
  obtain ⟨⟨l,hl⟩,⟨r,hr⟩⟩ := sides_of_failure C bad
  have low : (J∩C.L).Infinite := (Set.Iio_infinite l).mono (fun x hx=>by have h:=C.lower (le_of_lt hx) hl; exact ⟨Or.inl h,h⟩)
  have high : (J\C.L).Infinite := (Set.Ioi_infinite r).mono (fun x hx=>by have h:=C.upper (le_of_lt hx) hr; exact ⟨Or.inr h,fun hh=>Set.disjoint_left.mp C.separated hh h⟩)
  obtain ⟨n,t,test⟩ := adjacent_cut_witness K (.inl y) J C.L low high C.same bad
  obtain ⟨p,hp,pc⟩ := realize_left_count J C.L low high t.isLt.le
  let k := Width D n w
  let ψ := orbitAtom G (word y (mark D I p))
  refine ⟨k,ψ,?_⟩
  intro m
  obtain ⟨a,b,ha,hb,sep⟩ := common_extreme_banks (ι:=ι) (fun _:Unit=>C.L) (fun _:Unit=>C.R)
    (fun _=>C.lower) (fun _=>C.upper) (fun _=>⟨l,hl⟩) (fun _=>⟨r,hr⟩) ∅ (n+m+n)
  let dest := bankList a b sep (n+m)
  let src (i:Fin m) := bankList a b sep (n+i.val+1)
  choose g gd gm using fun i:Fin m=>ind (n+m+n) (src i) dest
  let yd (i:Fin m) := (g i).val y
  let words (j:Fin m) := (window t m j).trans dest
  let original (i j : Fin m) := (window t m j).trans (src i)
  refine ⟨yd,?_⟩
  intro j
  refine ⟨mark D I (words j),?_⟩
  intro i
  have hc := window_counts t i j C.L C.R C.separated a b sep (fun z=>(ha z).2 ()) (fun z=>(hb z).2 ())
  have hsub : ∀u,original i j u∈J := hc.1
  have count : leftCount C.L (original i j)=if j ≤ i then t.val+1 else t.val := hc.2
  have transport : MatchOrbit G ∅ (word y (mark D I (original i j))) (word (yd i) (mark D I (words j))) :=
    (match_word G D I y (yd i) (original i j) (words j)).mpr ⟨g i,rfl,gd i,fun u v=>gm i (window t m j u) v⟩
  change ψ.Realize (word (yd i) (mark D I (words j))) ↔ i < j
  rw [realize_orbitAtom]
  refine ⟨?_,?_⟩
  · intro yes
    by_contra notlt
    have bad' := test p (original i j) hp hsub pc (count.trans (ite_eq_left (le_of_not_gt notlt)))
    exact bad' ((match_named G D I y p (original i j)).mpr (yes.trans transport.symm))
  · intro lt
    have same := C.same n p (original i j) hp hsub (pc.trans (count.trans (ite_eq_right (not_le_of_gt lt))).symm)
    exact ((match_named G D I y p (original i j)).mp same).trans transport

/-- Singleton removal on an arbitrary finite-tuple row and arbitrary named constants.
The width of either the row or the future fixed formula does not enter the bound of one. -/
theorem tuple_row_one_exception_of_no_unary [Infinite α] [DecidableEq α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) (finite : liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤)
    (noH : ∀k (ψ : (actionLanguage G).Formula (Fin 0 ⊕ Fin k ⊕ Fin 1)),¬SingletonHalfGraphs G ψ)
    (D:Finset α) {w:ℕ} (I:ι→Fin w→α) (ind:TupleRowIndiscernible G D I) (y:α) :
    ∃e:Option ι,TupleRowIndiscernible G (insert y D) (fun j : {i:ι // some i ≠ e}=>I j.val) := by
  classical
  let H := pointTupleAction G D w
  let K (j:ι) : PointTupleSort α w := Sum.inr (I j)
  obtain ⟨C,e,cover⟩ := one_exception_cut_of_intersecting_intervals (G:=H) K (.inl y)
    (fun _ _ _ _ ha hb=>finite_labelled_liminf_tuple_intervals_intersect_any_order G oligo finite D I ind y ha hb)
  have good : OrbitIndiscernibleOn H K (C.L∪C.R) {Sum.inl y} := by
    by_contra bad
    obtain ⟨k,ψ,order⟩ := tuple_cut_yields_singleton_halfgraphs G D I ind y C bad
    exact noH k ψ order
  refine ⟨e,?_⟩
  intro n p q
  let v := OrderEmbedding.subtype (fun j : ι=>some j ≠ e)
  have h := good n (p.trans v) (q.trans v) (fun j=>cover _ (p j).property) (fun j=>cover _ (q j).property)
  obtain ⟨g,gy,gd,gm⟩ := (match_word G D I y y (p.trans v) (q.trans v)).mp ((match_named G D I y (p.trans v) (q.trans v)).mp h)
  exact ⟨g,fun x hx=>(mem_insert.mp hx).elim (fun eq=>by cases eq; exact gy) (gd x),gm⟩

#print axioms tuple_cut_yields_singleton_halfgraphs
#print axioms tuple_row_one_exception_of_no_unary
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:45:47Z
fca0b676abe908ebd8c7a00027354404c7965938630924c66f77b81f99f4a519  KiwiLean/R418/TupleUnaryCut.lean
'KiwiLean.R418.tuple_cut_yields_singleton_halfgraphs' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.tuple_row_one_exception_of_no_unary' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:45:50Z
fca0b676abe908ebd8c7a00027354404c7965938630924c66f77b81f99f4a519  KiwiLean/R418/TupleUnaryCut.lean
d8a370f12716ecb0b92b0ead97a58a210a3ae555d3cac80579feb0c9569f2daa  .lake/build/lib/lean/KiwiLean/R418/TupleUnaryCut.olean
```

## `KiwiLean/R418/FiniteParameterDeletion.lean`

```lean
import KiwiLean.R418.ComponentHalfGraphs
import Mathlib.Order.Interval.Set.Infinite

/-! A genuinely arbitrary-arity ordinary order table cannot survive a one-point deletion
rule for tuple-indiscernible rows. Adding k real parameters deletes at most k terms,
whereas one cut in 2(k+1) ordered terms leaves a point on both sides. -/
namespace KiwiLean.R418
open Finset Filter
variable {α : Type*}

abbrev DeletedIntRow (F : Finset ℤ) := {i : ℤ // i∉F}

def OnePointTupleDeletion [DecidableEq α] (G : Subgroup (Equiv.Perm α)) : Prop :=
  ∀ (ι : Type) [LinearOrder ι] [Infinite ι] [NoMinOrder ι] [NoMaxOrder ι]
    (D : Finset α) (w : ℕ) (I : ι→Fin w→α), TupleRowIndiscernible G D I → ∀y : α,
    ∃e : Option ι, TupleRowIndiscernible G (insert y D) (fun i : {j : ι // some j≠e}=>I i.val)

private theorem row_sub {κ ι : Type*} [LinearOrder κ] [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}
    {D : Finset α} {w : ℕ} {I : ι→Fin w→α} (ind : TupleRowIndiscernible G D I) (f : κ↪oι) :
    TupleRowIndiscernible G D (I ∘ f) := fun n p q=>ind n (p.trans f) (q.trans f)

/-- A finite parameter set, even with no control over where its points sit, can erase
no more row terms than its own cardinality. The survivors are taken in the original row. -/
theorem finite_parameters_delete_at_most [DecidableEq α] {G : Subgroup (Equiv.Perm α)}
    (one : OnePointTupleDeletion G) (D : Finset α) {w : ℕ} (I : ℤ→Fin w→α)
    (ind : TupleRowIndiscernible G D I) (Y : Finset α) :
    ∃F : Finset ℤ, F.card≤Y.card ∧ TupleRowIndiscernible G (Y∪D) (fun i : DeletedIntRow F=>I i.val) := by
  classical
  induction Y using Finset.induction_on with
  | empty =>
    refine ⟨∅,by simp,?_⟩
    rw [empty_union]
    exact row_sub ind (OrderEmbedding.ofStrictMono (fun i : DeletedIntRow ∅=>i.val) (fun _ _ h=>h))
  | @insert x Y hx ih =>
    obtain ⟨F,card,ok⟩ := ih
    let B := DeletedIntRow F
    let : Infinite B := F.finite_toSet.infinite_compl.to_subtype
    let : NoMinOrder B := ⟨fun i=>by
      obtain ⟨j,hj,free⟩ := ((Set.Iio_infinite i.val).sdiff F.finite_toSet).nonempty
      exact ⟨⟨j,free⟩,hj⟩⟩
    let : NoMaxOrder B := ⟨fun i=>by
      obtain ⟨j,hj,free⟩ := ((Set.Ioi_infinite i.val).sdiff F.finite_toSet).nonempty
      exact ⟨⟨j,free⟩,hj⟩⟩
    obtain ⟨e,good⟩ := one B (Y∪D) w (fun t : B=>I t.val) ok x
    rw [insert_union,card_insert_of_notMem hx]
    cases e with
    | none =>
      let emb : B↪o {t : B // some t≠none} :=
        OrderEmbedding.ofStrictMono (fun t=> ⟨t,by simp⟩) (fun _ _ h=>h)
      exact ⟨F,card.trans (Nat.le_succ _),row_sub good emb⟩
    | some t =>
      let castPoint (i : DeletedIntRow (insert t.val F)) : B :=
        ⟨i.val,fun h=>i.property (mem_insert_of_mem h)⟩
      have neq (i : DeletedIntRow (insert t.val F)) : some (castPoint i)≠some t := by
        intro he
        exact i.property (mem_insert.mpr (Or.inl (congrArg Subtype.val (Option.some.inj he))))
      let emb : DeletedIntRow (insert t.val F)↪o {v : B // some v≠some t} :=
        OrderEmbedding.ofStrictMono (fun i=>⟨castPoint i,neq i⟩) (fun _ _ h=>h)
      exact ⟨insert t.val F,(card_insert_le t.val F).trans (Nat.add_le_add_right card 1),row_sub good emb⟩

/-- A fixed tuple--tuple relation has arbitrary order tables, with a different
real parameter tuple allowed at each cut in each finite size. -/
def TupleHalfGraphTables {k w : ℕ} (R : (Fin k→α)→(Fin w→α)→Prop) : Prop :=
  ∀n,∃s : Fin n→Fin w→α,∀i : Fin n,∃a : Fin k→α,∀j,R a (s j) ↔ j < i

/-- Even for tuples of width zero, any arbitrary finite order pattern forces
an infinite ambient domain: different positions have different tuple values. -/
theorem tuple_halfgraphs_force_infinite {k w : ℕ} {R : (Fin k→α)→(Fin w→α)→Prop}
    (half : TupleHalfGraphTables R) : Infinite α := by
  rcases finite_or_infinite α with f|f
  · let : Finite α := f
    let n := Nat.card (Fin w→α)+1
    obtain ⟨s,cut⟩ := half n
    have no (u v : Fin n) (lt : u < v) (e : s u=s v) : False := by
      obtain ⟨x,h⟩ := cut v
      exact ((h v).not.mpr (lt_irrefl _)) (e ▸ (h u).mpr lt)
    have inj : Function.Injective s := fun i j e=>le_antisymm (le_of_not_gt (fun h=>no j i h e.symm)) (le_of_not_gt (fun h=>no i j h e))
    have bound := Nat.card_le_card_of_injective s inj; rw [Nat.card_fin] at bound; dsimp only [n] at bound; omega
  · exact f

private theorem cut_conjugate {G : Subgroup (Equiv.Perm α)} {k w n : ℕ}
    (R : (Fin k→α)→(Fin w→α)→Prop)
    (inv : ∀(g:G) a b, R (g.val ∘ a) (g.val ∘ b) ↔ R a b)
    {s t : Fin n→Fin w→α} (g : G) (mv : ∀i j,g.val (s i j)=t i j)
    (cuts : ∀i : Fin n,∃a : Fin k→α,∀j,R a (s j) ↔ j < i) :
    ∀i : Fin n,∃a : Fin k→α,∀j,R a (t j) ↔ j < i := by
  intro i
  obtain ⟨a,yes⟩ := cuts i
  refine ⟨g.val∘a,fun j=>?_⟩
  have move : g.val∘s j=t j := funext (mv j)
  rw [←move]
  exact (inv g _ _).trans (yes j)

private def rowPoint {κ : Type*} [LinearOrder κ] (x : κ) : Fin 1↪oκ :=
  OrderEmbedding.ofStrictMono (fun _=>x) (fun _ _ h=>(not_lt_of_ge (le_of_eq (Subsingleton.elim _ _)) h).elim)

/-- Genuine full-arity ordinary stability of the original orbit action, proved by
retaining at least one test on both sides of a single cut. The relation need not be
given syntactically; invariance under the actual permutation group is enough. -/
theorem no_tuple_order_of_one_point_deletion [DecidableEq α] [Infinite α]
    (G : Subgroup (Equiv.Perm α)) (oligo : ∀n,Finite (TupleOrbits G α n)) (one : OnePointTupleDeletion G)
    {k w : ℕ} (R : (Fin k→α)→(Fin w→α)→Prop)
    (inv : ∀(g:G) a b, R (g.val ∘ a) (g.val ∘ b) ↔ R a b) : ¬TupleHalfGraphTables R := by
  classical
  intro half
  let P (n : ℕ) (s : Fin n→Fin w→α) := ∀i : Fin n,∃a : Fin k→α,∀j,R a (s j) ↔ j < i
  obtain ⟨I,ind,all⟩ := hereditary_tuple_row_em G oligo ∅ w P (by
    intro n s t g _ mv
    exact ⟨cut_conjugate R inv g mv,cut_conjugate R inv g⁻¹ (fun i j=>(g.val.symm_apply_eq).mpr (mv i j).symm)⟩)
    (by intro n m s e ok c; obtain ⟨a,ha⟩ := ok (e c); exact ⟨a,fun j=>(ha (e j)).trans e.lt_iff_lt⟩) half
  let n := 2*(k+1)
  let t : Fin n↪oℤ := OrderEmbedding.ofStrictMono (fun j : Fin n=>(j.val:ℤ)) (fun a b h=>Int.ofNat_lt.mpr h)
  let cut : Fin n := ⟨k+1,by dsimp only [n]; omega⟩
  obtain ⟨a,ha⟩ := all n t cut
  let Y := univ.image a
  obtain ⟨F,sz,good⟩ := finite_parameters_delete_at_most one ∅ I ind Y
  have lim : F.card≤k := sz.trans (by simpa only [Y,card_univ,Fintype.card_fin] using (card_image_le (f:=a) (s:=univ)))
  have escape (u : Fin (k+1)↪ℤ) : ∃i,u i∉F := by
    by_contra! h
    have sub : univ.map u ⊆F := by rintro x hx; obtain ⟨j,_,rfl⟩ := mem_map.mp hx; exact h j
    have large := card_le_card sub
    rw [card_map,card_univ,Fintype.card_fin] at large
    omega
  let lo : Fin (k+1)↪Fin n := ⟨fun j=>⟨j.val,by dsimp only [n]; omega⟩,fun _ _ h=>Fin.ext (congrArg (Fin.val : Fin n→ℕ) h)⟩
  let hi : Fin (k+1)↪Fin n := ⟨fun j=>⟨k+1+j.val,by dsimp only [n]; omega⟩,fun x y h=>Fin.ext (Nat.add_left_cancel (congrArg (Fin.val : Fin n→ℕ) h))⟩
  obtain ⟨l,hl⟩ := escape (lo.trans t.toEmbedding)
  obtain ⟨u,hu⟩ := escape (hi.trans t.toEmbedding)
  let lhs : DeletedIntRow F := ⟨t (lo l),hl⟩
  let rhs : DeletedIntRow F := ⟨t (hi u),hu⟩
  obtain ⟨g,fg,move⟩ := good 1 (rowPoint lhs) (rowPoint rhs)
  have fixed : g.val∘a=a := funext (fun j=>fg _ (mem_union_left _ (mem_image_of_mem a (mem_univ j))))
  have moved : g.val∘I (t (lo l))=I (t (hi u)) := funext (fun j=>move 0 j)
  have transported := inv g a (I (t (lo l)))
  rw [fixed,moved] at transported
  have yes := (ha (lo l)).mpr (show lo l < cut from l.isLt)
  have no := (ha (hi u)).not.mpr (show ¬hi u < cut by change ¬k+1+u.val < k+1; omega)
  exact no (transported.mpr yes)

#print axioms finite_parameters_delete_at_most
#print axioms no_tuple_order_of_one_point_deletion
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:44:59Z
1a00d4b70c87ecab9daf991d028f597c9a16c6209ad287e745a6dfd1e2ebecf6  KiwiLean/R418/FiniteParameterDeletion.lean
'KiwiLean.R418.finite_parameters_delete_at_most' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.no_tuple_order_of_one_point_deletion' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:45:02Z
1a00d4b70c87ecab9daf991d028f597c9a16c6209ad287e745a6dfd1e2ebecf6  KiwiLean/R418/FiniteParameterDeletion.lean
c053183076ae537e48550e9f98a3c0fd5530bd5304ab27a639224140756f0f7b  .lake/build/lib/lean/KiwiLean/R418/FiniteParameterDeletion.olean
```

## `KiwiLean/R418/FiniteRateOrdinaryStability.lean`

```lean
import KiwiLean.R418.FiniteParameterDeletion
import KiwiLean.R418.TupleUnaryCut
import KiwiLean.R418.QuotientTrichotomy

/-! Ordinary (arbitrary tuple/tuple) stability for the genuine finite-rate component
quotient, proved from its real orbit geometry. No unary reduction theorem, stability
classification, or hypothesis about indiscernible sequences is assumed. -/
namespace KiwiLean.R418
open Filter
open scoped NNReal ENNReal Topology
variable {α β : Type*}

/-- The deletion rule, and hence arbitrary tuple/tuple stability, follows from
finite lower labelled growth as soon as unary order tables are excluded. -/
theorem finite_rate_no_invariant_tuple_order (G : Subgroup (Equiv.Perm β))
    (oligo : ∀n,Finite (TupleOrbits G β n)) (finite : liminf (rootRate (tupleOrbitSeq G β)) atTop≠⊤)
    (noH : ∀k (ψ : (actionLanguage G).Formula (Fin 0 ⊕ Fin k ⊕ Fin 1)),¬SingletonHalfGraphs G ψ)
    {k w : ℕ} (R : (Fin k→β)→(Fin w→β)→Prop)
    (inv : ∀(g:G) a b, R (g.val ∘ a) (g.val ∘ b) ↔ R a b) : ¬TupleHalfGraphTables R := by
  classical
  intro half
  let : Infinite β := tuple_halfgraphs_force_infinite half
  apply no_tuple_order_of_one_point_deletion G oligo _ R inv half
  intro ι _ _ _ _ D w I ind y
  exact tuple_row_one_exception_of_no_unary G oligo finite noH D I ind y

/-- A canonical first-order formula of any two tuple widths is genuinely group-invariant. -/
theorem finite_rate_no_tuple_order (G : Subgroup (Equiv.Perm β))
    (oligo : ∀n,Finite (TupleOrbits G β n)) (finite : liminf (rootRate (tupleOrbitSeq G β)) atTop≠⊤)
    (noH : ∀k (ψ : (actionLanguage G).Formula (Fin 0 ⊕ Fin k ⊕ Fin 1)),¬SingletonHalfGraphs G ψ)
    {k w : ℕ} (ψ : (actionLanguage G).Formula (Fin 0 ⊕ Fin k ⊕ Fin w)) :
    ¬TupleHalfGraphTables (fun (a : Fin k→β) b=>ψ.Realize (Sum.elim Fin.elim0 (Sum.elim a b))) := by
  apply finite_rate_no_invariant_tuple_order G oligo finite noH
  intro g a b
  let v := Sum.elim (Fin.elim0 : Fin 0→β) (Sum.elim a b)
  have e : (actionLanguageEquiv G g) ∘ v=Sum.elim Fin.elim0 (Sum.elim (g.val∘a) (g.val∘b)) := by
    funext j; rcases j with t|t|t; exact Fin.elim0 t; rfl; rfl
  have h := FirstOrder.Language.StrongHomClass.realize_formula (actionLanguageEquiv G g) ψ (v:=v)
  rw [e] at h; exact h

/-- The quotient of the genuine component partition has no ordinary arbitrary-arity
order property. Its domain need not itself be infinite or countable. -/
theorem component_finite_rate_no_tuple_order [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) (Q : Subgroup (Equiv.Perm (GenuineComponents G ℚ)))
    (cover : (componentAction G ℚ).range ≤ Q)
    (finite : liminf (rootRate (tupleOrbitSeq Q (GenuineComponents G ℚ))) atTop≠⊤)
    {k w : ℕ} (ψ : (actionLanguage Q).Formula (Fin 0 ⊕ Fin k ⊕ Fin w)) :
    ¬TupleHalfGraphTables (fun (a : Fin k→GenuineComponents G ℚ) b=>ψ.Realize (Sum.elim Fin.elim0 (Sum.elim a b))) := by
  have qfin (n) : Finite (TupleOrbits Q (GenuineComponents G ℚ) n) := by
    let : Finite (TupleOrbits G α n) := oligo n
    let e := (component_tuple_orbits_embed G ℚ Q cover n).some
    exact Finite.of_injective e e.injective
  exact finite_rate_no_tuple_order Q qfin finite (component_finite_rate_forbids_patterns G oligo Q cover finite).1 ψ

/-- It already suffices that the *original action* has finite normalized lower growth. -/
theorem original_finite_rate_no_component_tuple_order [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) (Q : Subgroup (Equiv.Perm (GenuineComponents G ℚ)))
    (cover : (componentAction G ℚ).range ≤ Q) (finite : liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤)
    {k w : ℕ} (ψ : (actionLanguage Q).Formula (Fin 0 ⊕ Fin k ⊕ Fin w)) :
    ¬TupleHalfGraphTables (fun (a : Fin k→GenuineComponents G ℚ) b=>ψ.Realize (Sum.elim Fin.elim0 (Sum.elim a b))) := by
  have qlow : liminf (rootRate (tupleOrbitSeq Q (GenuineComponents G ℚ))) atTop ≤
      liminf (rootRate (tupleOrbitSeq G α)) atTop := by
    apply liminf_le_liminf (Eventually.of_forall ?_)
    intro n
    let : Finite (TupleOrbits G α n) := oligo n
    apply ENNReal.coe_le_coe.mpr
    apply NNReal.rpow_le_rpow _ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast component_orbit_count_le G ℚ Q cover n
  exact component_finite_rate_no_tuple_order G oligo Q cover (qlow.trans_lt (lt_top_iff_ne_top.mpr finite)).ne ψ

#print axioms finite_rate_no_invariant_tuple_order
#print axioms component_finite_rate_no_tuple_order
#print axioms original_finite_rate_no_component_tuple_order
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:47:26Z
d9d694a85844a5f0ed4919d2cd811792265e2a178046f2c9e6bf416c0e2d165a  KiwiLean/R418/FiniteRateOrdinaryStability.lean
'KiwiLean.R418.finite_rate_no_invariant_tuple_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.component_finite_rate_no_tuple_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.original_finite_rate_no_component_tuple_order' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:47:29Z
d9d694a85844a5f0ed4919d2cd811792265e2a178046f2c9e6bf416c0e2d165a  KiwiLean/R418/FiniteRateOrdinaryStability.lean
c8bbbf080267737ddf4aa305c41328214c09032cc21ea2fe134f48b8ba5c4295  .lake/build/lib/lean/KiwiLean/R418/FiniteRateOrdinaryStability.olean
```

## `KiwiLean/R418/ModelTupleOrders.lean`

```lean
import KiwiLean.R418.ModelPatternTransfer
import KiwiLean.R418.FirstOrderTrichotomy

/-! Absence of the full order property uses this convention, allowing *tuples on both
sides*. A separate model of the original complete theory is allowed for each finite order
table. The entire table transfers simultaneously, not merely its individual true entries. -/
namespace KiwiLean.R418
open FirstOrder FirstOrder.Language
open scoped FirstOrder
universe u

/-- The order property of a fixed arbitrary-arity formula in the complete theory. -/
def TheoryHasTupleOrder (L : Language.{0,u}) (T:L.Theory) {k w:ℕ}
    (ψ:L.Formula (Fin 0 ⊕ Fin k ⊕ Fin w)) : Prop :=
  ∀ n : ℕ, ∃ (M:T.ModelType.{0,u,u}) (a:Fin n→Fin k→M) (b:Fin n→Fin w→M),
    ∀i j,ψ.Realize (Sum.elim Fin.elim0 (Sum.elim (a i) (b j))) ↔ j < i

/-- Usual ordinary stability in its no-order-property form. Constants can always be
carried unchanged in one of the tuple arguments, so no parameter-free restriction is lost. -/
def TheoryStableByOrder (L : Language.{0,u}) (T:L.Theory) : Prop :=
  ∀ k w (ψ:L.Formula (Fin 0 ⊕ Fin k ⊕ Fin w)),¬TheoryHasTupleOrder L T ψ

/-- As in the original stable coding theorem: both sides of the grid and the named
cell are singletons; finitely many distinct or repeated parameters are permitted. -/
def TheoryHasCoding (L : Language.{0,u}) (T:L.Theory) : Prop :=
  ∃ (p:ℕ) (ψ:L.Formula (GridVariables p 1 1)),TheoryHasUnaryCellCoding L T ψ

/-- The exact remaining structural assertion after ordinary stability is proved for the
actual quotient: a countable omega-categorical stable theory without coding has an
actually cellular full automorphism group. These are precisely nonnumerical consequences
of Baldwin–Shelah, plus Bodor/Lachlan on monadically stable structures. Not postulated as
an axiom, and neither a cellular conclusion nor any model-theoretic theorem is asserted here. -/
def StableNoCodingCellularity : Prop :=
  ∀ (L:Language.{0,u}) [L.IsRelational] [Countable L.Symbols] (β:Type u)
    [L.Structure β] [Countable β] [Infinite β] (Q:Subgroup (_root_.Equiv.Perm β)),
    Cardinal.aleph0.{u}.Categorical (L.completeTheory β) →
    (∀g : _root_.Equiv.Perm β,g∈Q ↔ ∃e:β ≃[L] β,e.toEquiv=g) →
    TheoryStableByOrder L (L.completeTheory β) → ¬TheoryHasCoding L (L.completeTheory β) → CellularGenerated Q

/-- Full tuple order tables are witnessed back in the actual group if they are witnessed
in any model at all. The coordinate widths, repetitions and cross-parameter equalities are
unrestricted, including zero and all finite widths. -/
theorem tuple_order_in_original {α : Type u} [Infinite α] (Q:Subgroup (_root_.Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits Q α n)) {k w:ℕ} (ψ : (actionLanguage Q).Formula (Fin 0 ⊕ Fin k ⊕ Fin w))
    (half : TheoryHasTupleOrder (actionLanguage Q) ((actionLanguage Q).completeTheory α) ψ) :
    ∀n,∃s:Fin n→Fin w→α,∀i:Fin n,∃a:Fin k→α,∀j,ψ.Realize (Sum.elim Fin.elim0 (Sum.elim a (s j))) ↔ j < i := by
  intro n
  obtain ⟨M,a,b,reads⟩ := half n
  let X := (Fin n×Fin k) ⊕ (Fin n×Fin w)
  let t : X→M := Sum.elim (Function.uncurry a) (Function.uncurry b)
  obtain ⟨o,all⟩ := canonical_model_tuple_type Q oligo X M t
  let v : X→α := o.out
  refine ⟨fun j x=>v (.inr (j,x)),fun i=>⟨fun x=>v (.inl (i,x)),?_⟩⟩
  intro j
  let f : Fin 0 ⊕ Fin k ⊕ Fin w→X := Sum.elim Fin.elim0 (Sum.elim (fun x=>.inl (i,x)) (fun x=>.inr (j,x)))
  have eval := all (ψ.relabel f)
  rw [Formula.realize_relabel,Formula.realize_relabel] at eval
  have left : t∘f=Sum.elim Fin.elim0 (Sum.elim (a i) (b j)) := by
    funext x; rcases x with x|x|x; exact Fin.elim0 x; rfl; rfl
  have right : o.out∘f=Sum.elim Fin.elim0 (Sum.elim (fun x=>v (.inl (i,x))) (fun x=>v (.inr (j,x)))) := by
    funext x; rcases x with x|x|x; exact Fin.elim0 x; rfl; rfl
  rw [left,right] at eval
  exact eval.symm.trans (reads i j)

#print axioms tuple_order_in_original
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:44:51Z
e82055c95f403e4e715f7c7b4052b2e1a02899ffa41a92a8f6f535b8b44e5e8d  KiwiLean/R418/ModelTupleOrders.lean
'KiwiLean.R418.tuple_order_in_original' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:44:54Z
e82055c95f403e4e715f7c7b4052b2e1a02899ffa41a92a8f6f535b8b44e5e8d  KiwiLean/R418/ModelTupleOrders.lean
b1c1a216a8dec65191e25f62c90ddaad472ec7041dce6e4d61b49581e179af76  .lake/build/lib/lean/KiwiLean/R418/ModelTupleOrders.olean
```

## `KiwiLean/R418/StableQuotientReduction.lean`

```lean
import KiwiLean.R418.ModelTupleOrders
import KiwiLean.R418.FiniteRateOrdinaryStability
import KiwiLean.R418.ClassificationReduction

/-! Precisely where the genuine deep structural classification remains. The ordinary
stability and failure of coding of the *whole actual quotient theory* are theorems below,
not caller-supplied. Its action is the fully verified omega-categorical canonical action.
The general Cameron limits follow if one supplies just the classical nonnumerical
stable-no-coding cellularity theorem. -/
namespace KiwiLean.R418
open Filter
open scoped NNReal ENNReal Topology FirstOrder
universe u
variable {α : Type u}

/-- Actual model-theoretic stability (arbitrary tuple/tuple order property in every
model of the complete canonical theory) together with absence of ordinary coding in
that theory. Both facts are derived solely from genuine orbit hypotheses. -/
theorem genuine_quotient_theory_stable_no_coding [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) (Q : Subgroup (Equiv.Perm (GenuineComponents G ℚ)))
    (cover : (componentAction G ℚ).range ≤ Q) [Infinite (GenuineComponents G ℚ)]
    (finite : liminf (rootRate (tupleOrbitSeq Q (GenuineComponents G ℚ))) atTop≠⊤) :
    TheoryStableByOrder (actionLanguage Q) ((actionLanguage Q).completeTheory (GenuineComponents G ℚ)) ∧
    ¬TheoryHasCoding (actionLanguage Q) ((actionLanguage Q).completeTheory (GenuineComponents G ℚ)) := by
  have qfin (n) : Finite (TupleOrbits Q (GenuineComponents G ℚ) n) := by
    let : Finite (TupleOrbits G α n) := oligo n
    let e := (component_tuple_orbits_embed G ℚ Q cover n).some
    exact Finite.of_injective e e.injective
  refine ⟨fun _ _ ψ half=>component_finite_rate_no_tuple_order G oligo Q cover finite ψ (tuple_order_in_original Q qfin ψ half),?_⟩
  rintro ⟨p,ψ,h⟩
  apply (component_finite_rate_forbids_patterns G oligo Q cover finite).2 p 1 1 ψ
  intro m
  obtain ⟨N,t,A,B,C,c⟩ := h m
  exact formula_grid_in_original Q qfin N ψ t A B C c

theorem quotient_cellular_of_stable_no_coding [Countable α] [Infinite α]
    (outside : StableNoCodingCellularity.{u}) (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) : QuotientCellularClassificationInput G := by
  classical
  intro inf _ finite
  let β := GenuineComponents G ℚ
  let : Countable β := Quotient.countable
  let : Infinite β := inf
  let Q := finiteAgreementClosure (componentAction G ℚ).range
  let L := actionLanguage Q
  have cont : (componentAction G ℚ).range≤Q := le_finiteAgreementClosure _
  have qfin (n) : Finite (TupleOrbits Q β n) := by
    let : Finite (TupleOrbits G α n) := oligo n
    let e := (component_tuple_orbits_embed G ℚ Q cont n).some
    exact Finite.of_injective e e.injective
  have th := genuine_quotient_theory_stable_no_coding G oligo Q cont finite
  let : L.IsRelational := fun _=>inferInstanceAs (IsEmpty Empty)
  let : ∀n,Finite (L.Relations n) := fun n=>finite_assignment_orbits Q (Fin n) (qfin _)
  let : Countable L.Symbols := by
    change Countable ((Σ n : ℕ,Empty) ⊕ (Σ n : ℕ,L.Relations n)); infer_instance
  apply outside L β Q (canonical_countable_categoricity Q qfin) _ th.1 th.2
  intro g
  simpa only [show finiteAgreementClosure Q=Q from finiteAgreementClosure_idempotent _] using closure_iff_canonical_automorphism Q g

/-- Full Cameron limits in the original ranges on arbitrary infinite degrees, with only
Baldwin–Shelah plus Bodor's structural implication for stable non-coding theories left.
No arbitrary tuple instability dichotomy or singleton-order theorem is assumed. -/
theorem cameron_limits_of_stable_no_coding_structure [Infinite α] [DecidableEq α]
    (outside : StableNoCodingCellularity.{u}) (G:Subgroup (Equiv.Perm α)) (oligo:∀n,Finite (TupleOrbits G α n)) :
    (∃A:ℝ≥0∞,Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 A)) ∧
    (∃B:ℝ≥0∞,1≤B ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 B)) := by
  classical
  obtain ⟨D,count,inf,K,fin,counts⟩ := countable_model_orbit_counts G oligo
  let : Countable D := count.to_subtype; let : Infinite D := inf.to_subtype
  have classK := quotient_cellular_of_stable_no_coding outside K fin
  have L : tupleOrbitSeq K D=tupleOrbitSeq G α := funext (fun n=>by simp only [tupleOrbitSeq,(counts n).1])
  have U : setOrbitSeq K D=setOrbitSeq G α := funext (fun n=>by simp only [setOrbitSeq,(counts n).2])
  rw [←L,←U]
  refine ⟨⟨_,labelled_limit_from_cellular_quotient K fin classK⟩,⟨_,actual_set_liminf_one_le K ?_,unlabelled_limit_from_quotient_classification K fin classK⟩⟩
  intro n
  let : Finite (TupleOrbits K D n) := fin n
  exact set_orbits_finite_of_tuple_orbits n

#print axioms genuine_quotient_theory_stable_no_coding
#print axioms cameron_limits_of_stable_no_coding_structure
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:47:41Z
24b8c5ec9a3ee700b5346c2df07a1b93ba7f260eecb1ea9761618d0da3184448  KiwiLean/R418/StableQuotientReduction.lean
'KiwiLean.R418.genuine_quotient_theory_stable_no_coding' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.cameron_limits_of_stable_no_coding_structure' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:47:51Z
24b8c5ec9a3ee700b5346c2df07a1b93ba7f260eecb1ea9761618d0da3184448  KiwiLean/R418/StableQuotientReduction.lean
53b44058bbe43ea971f8ac4e67a824cce958e2b757d844e7d48a9f3716334dd4  .lake/build/lib/lean/KiwiLean/R418/StableQuotientReduction.olean
```

## Manifest

```json
[
  {
    "path": "KiwiLean/R418/UnaryCutBank.lean",
    "source_sha256": "754ee517673db7979186c1af7818cda4a9669aeda725e292fa2edd2b8dd91109",
    "olean_sha256": "7db3eb52d87fd3642b50c817f1895a8ca85cd6354cc853f5f7cd34e5e9ab9ccc",
    "axioms": {
      "KiwiLean.R418.UnaryCutBank.window_counts": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/UnaryCutCoordinates.lean",
    "source_sha256": "b7b3130849be0b3424c4fe94090be2e21a266cdeb70c62e2fe4bc35d9447871b",
    "olean_sha256": "257d54287a0015be68ec8935a2b844ec535f42ac74d20f25b955d6dd090242ce",
    "axioms": {
      "KiwiLean.R418.UnaryCutCoordinates.match_named": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/TupleUnaryCut.lean",
    "source_sha256": "fca0b676abe908ebd8c7a00027354404c7965938630924c66f77b81f99f4a519",
    "olean_sha256": "d8a370f12716ecb0b92b0ead97a58a210a3ae555d3cac80579feb0c9569f2daa",
    "axioms": {
      "KiwiLean.R418.tuple_cut_yields_singleton_halfgraphs": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.tuple_row_one_exception_of_no_unary": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/FiniteParameterDeletion.lean",
    "source_sha256": "1a00d4b70c87ecab9daf991d028f597c9a16c6209ad287e745a6dfd1e2ebecf6",
    "olean_sha256": "c053183076ae537e48550e9f98a3c0fd5530bd5304ab27a639224140756f0f7b",
    "axioms": {
      "KiwiLean.R418.finite_parameters_delete_at_most": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.no_tuple_order_of_one_point_deletion": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/FiniteRateOrdinaryStability.lean",
    "source_sha256": "d9d694a85844a5f0ed4919d2cd811792265e2a178046f2c9e6bf416c0e2d165a",
    "olean_sha256": "c8bbbf080267737ddf4aa305c41328214c09032cc21ea2fe134f48b8ba5c4295",
    "axioms": {
      "KiwiLean.R418.finite_rate_no_invariant_tuple_order": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.component_finite_rate_no_tuple_order": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.original_finite_rate_no_component_tuple_order": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/ModelTupleOrders.lean",
    "source_sha256": "e82055c95f403e4e715f7c7b4052b2e1a02899ffa41a92a8f6f535b8b44e5e8d",
    "olean_sha256": "b1c1a216a8dec65191e25f62c90ddaad472ec7041dce6e4d61b49581e179af76",
    "axioms": {
      "KiwiLean.R418.tuple_order_in_original": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/StableQuotientReduction.lean",
    "source_sha256": "24b8c5ec9a3ee700b5346c2df07a1b93ba7f260eecb1ea9761618d0da3184448",
    "olean_sha256": "53b44058bbe43ea971f8ac4e67a824cce958e2b757d844e7d48a9f3716334dd4",
    "axioms": {
      "KiwiLean.R418.genuine_quotient_theory_stable_no_coding": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.cameron_limits_of_stable_no_coding_structure": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  }
]
```

