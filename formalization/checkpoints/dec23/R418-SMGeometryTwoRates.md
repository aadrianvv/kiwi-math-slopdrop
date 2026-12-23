# R418: intrinsic exchange and unrestricted finite hereditary-height rates

Two genuine new strict end results: arbitrary finite strong-minimal named orbit closures admit actual exchange; independently, both original Cameron rates (0,1) hold throughout every finite height built from genuine supported groups over cellular shells. The attached separate pending bridge does not prove general classification.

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
      "module": "StronglyMinimalOrbitGeometry",
      "source_sha256": "f8fe10e73b43a27abc166bd8d37c990c253b5ed6a3f09f5d7033e3668ea543bb",
      "object_sha256": "ca10a26c4c716f7f43740c36d5393bfcade36f95608d7a603b62c26f765dde2e",
      "strict_log": "START=2026-12-23T03:08:19Z\nf8fe10e73b43a27abc166bd8d37c990c253b5ed6a3f09f5d7033e3668ea543bb  KiwiLean/R418/StronglyMinimalOrbitGeometry.lean\n'KiwiLean.R418.StronglyMinimalAction.finite_algebraic_closure' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'KiwiLean.R418.StronglyMinimalAction.alg_trans' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.StronglyMinimalAction.alg_exchange' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T03:08:22Z\nf8fe10e73b43a27abc166bd8d37c990c253b5ed6a3f09f5d7033e3668ea543bb  KiwiLean/R418/StronglyMinimalOrbitGeometry.lean\nca10a26c4c716f7f43740c36d5393bfcade36f95608d7a603b62c26f765dde2e  .lake/build/lib/lean/KiwiLean/R418/StronglyMinimalOrbitGeometry.olean\n"
    },
    {
      "module": "HereditaryExactRates",
      "source_sha256": "b6d1d2e83fa51702b0b1913468e0942a6b1bd113e3e166c66c0fc73269ffcc42",
      "object_sha256": "ed3d967a9bc790969b0b26254d79ba73cd09b8798e6d7c8b12999e289953168e",
      "strict_log": "START=2026-12-23T03:08:22Z\nb6d1d2e83fa51702b0b1913468e0942a6b1bd113e3e166c66c0fc73269ffcc42  KiwiLean/R418/HereditaryExactRates.lean\n'KiwiLean.R418.omega_partitioned_exact_rates' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T03:08:25Z\nb6d1d2e83fa51702b0b1913468e0942a6b1bd113e3e166c66c0fc73269ffcc42  KiwiLean/R418/HereditaryExactRates.lean\ned3d967a9bc790969b0b26254d79ba73cd09b8798e6d7c8b12999e289953168e  .lake/build/lib/lean/KiwiLean/R418/HereditaryExactRates.olean\n"
    }
  ]
}
```

## `KiwiLean/R418/StronglyMinimalOrbitGeometry.lean`

```lean
import KiwiLean.R418.FiniteInvariantFormulas
import Mathlib.Order.Filter.Cofinite

/-! True algebraic closure over finite named sets in a permutation action. In an
orbit-strongly-minimal action each finite point stabilizer has a cofinite orbit.
No model decomposition or matroid is assumed in the exchange argument. -/
namespace KiwiLean.R418.StronglyMinimalAction
open Finset Filter
variable {α : Type*} (G : Subgroup (Equiv.Perm α))

def Fixes (D : Finset α) (g:G) := ∀x∈D,g.val x=x

def over (D : Finset α) (x:α) : Set α := {y|∃g:G,Fixes G D g ∧ g.val x=y}

def Alg (D : Finset α) (x:α) : Prop := (over G D x).Finite

/-- The orbit formulation of strong minimality: outside a finite exception, all
singletons have one type over the named finite set. -/
def OneGenericOrbit : Prop := ∀D : Finset α,∃ E : Finset α,∀ x∉E,∀y∉E,y∈over G D x

theorem fixes_one (D : Finset α) : Fixes G D 1 := fun _ _=>rfl
theorem fixes_inv {D : Finset α} {g:G} (fg:Fixes G D g) : Fixes G D g⁻¹ := fun x hx=>g.val.symm_apply_eq.mpr (fg x hx).symm
theorem fixes_mul {D : Finset α} {g h:G} (fg:Fixes G D g) (fh:Fixes G D h) : Fixes G D (g*h) :=
  fun x hx=>(congrArg g.val (fh x hx)).trans (fg x hx)
theorem fixes_of_subset {D E : Finset α} {g : G} (h:Fixes G E g) (le:D⊆E) : Fixes G D g := fun x hx=>h x (le hx)

theorem over_refl (D : Finset α) (x:α) : x∈over G D x := ⟨1,fixes_one G D,rfl⟩
theorem over_symm {D : Finset α} {x y:α} : y∈over G D x→x∈over G D y := by
  rintro ⟨g,fg,ex⟩; exact ⟨g⁻¹,fixes_inv G fg,g.val.symm_apply_eq.mpr ex.symm⟩
theorem over_trans {D : Finset α} {x y z:α} : y∈over G D x→z∈over G D y→z∈over G D x := by
  rintro ⟨g,fg,ex⟩ ⟨h,fh,ey⟩; exact ⟨h*g,fixes_mul G fh fg,(congrArg h.val ex).trans ey⟩
theorem over_eq {D : Finset α} {x y:α} (h:y∈over G D x) : over G D x=over G D y :=
  Set.ext (fun _=>⟨over_trans G (over_symm G h),over_trans G h⟩)

theorem alg_base {D : Finset α} {x:α} (hx:x∈D) : Alg G D x := by
  apply (Set.finite_singleton x).subset
  rintro _ ⟨g,fg,rfl⟩; exact fg x hx

theorem alg_mono {D E : Finset α} (de:D⊆E) {x:α} (alg:Alg G D x) : Alg G E x :=
  alg.subset (fun _ ⟨g,fg,e⟩=>⟨g,fixes_of_subset G fg de,e⟩)

theorem finite_algebraic_closure [Infinite α] (sm:OneGenericOrbit G) (D : Finset α) : {x|Alg G D x}.Finite := by
  obtain ⟨E,he⟩ := sm D
  apply E.finite_toSet.subset
  intro x hx
  by_contra xfree
  exact ((E.finite_toSet.infinite_compl).mono (by intro y hy; exact he x xfree y hy)) hx

theorem nongeneric_complement_finite [Infinite α] (sm:OneGenericOrbit G) {D : Finset α} {x:α} (hx:¬Alg G D x) :
    (over G D x)ᶜ.Finite := by
  obtain ⟨E,he⟩ := sm D
  obtain ⟨t,xt,off⟩ := ((show (over G D x).Infinite from hx).sdiff E.finite_toSet).nonempty
  apply E.finite_toSet.subset
  intro y hy; by_contra free
  exact hy (over_trans G xt (he t off y free))

theorem generic_pair_match [Infinite α] (sm:OneGenericOrbit G) {D : Finset α} {x y : α}
    (hx : ¬Alg G D x) (hy : ¬Alg G D y) : y∈over G D x := by
  obtain ⟨t,ty,tx⟩ := ((show (over G D y).Infinite from hy).sdiff (nongeneric_complement_finite G sm hx)).nonempty
  exact over_trans G (Classical.not_not.mp tx) (over_symm G ty)

/-- Adding an already algebraic parameter cannot create a new real algebraic point:
a finite index over-orbit is a finite union of finite translates of the lower one. -/
theorem alg_trans [DecidableEq α] {D : Finset α} {a b:α} (aa:Alg G D a) (ab:Alg G (insert a D) b) : Alg G D b := by
  classical
  let E := over G D a
  choose f fix reach using (fun y:E=>y.property)
  let W (y:E) := (f y).val '' (over G (insert a D) b)
  let : Finite E := aa.to_subtype
  have fin : (⋃ y:E,W y).Finite := Set.finite_iUnion (fun y=>ab.image (f y).val)
  apply fin.subset
  rintro z ⟨g,fg,rfl⟩
  let y:E := ⟨g.val a,⟨g,fg,rfl⟩⟩
  apply Set.mem_iUnion.mpr; refine ⟨y, (f y).val.symm (g.val b),?_,(f y).val.apply_symm_apply _⟩
  let h:G := (f y)⁻¹*g
  refine ⟨h,?_,rfl⟩
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact (f y).val.symm_apply_eq.mpr (reach y).symm
  · exact fixes_mul G (fixes_inv G (fix y)) fg x hx

/-- The real joint orbit of (a,b) over D, not a separately postulated definable
correspondence. Its home fibre is exactly the stabilizer orbit after naming a. -/
def pairOrbit (D : Finset α) (a b x y:α) := ∃g:G,Fixes G D g ∧ g.val a=x ∧ g.val b=y

theorem pair_row [DecidableEq α] (D : Finset α) (a b x:α) (g:G) (fg:Fixes G D g) (e:g.val a=x) :
    {y|pairOrbit G D a b x y}=g.val '' over G (insert a D) b := by
  ext y
  constructor
  · rintro ⟨h,fh,ha,hb⟩
    refine ⟨g.val.symm y,⟨g⁻¹*h,?_,?_⟩,g.val.apply_symm_apply _⟩
    · intro t ht; rcases mem_insert.mp ht with rfl|ht
      · exact g.val.symm_apply_eq.mpr (ha.trans e.symm)
      · exact fixes_mul G (fixes_inv G fg) fh _ ht
    · exact congrArg g.val.symm hb
  · rintro ⟨t,⟨h,fh,hb⟩,rfl⟩
    refine ⟨g*h,fixes_mul G fg (fixes_of_subset G fh (subset_insert _ _)),?_,congrArg g.val hb⟩
    exact (congrArg g.val (fh _ (mem_insert_self _ _))).trans e

theorem alg_exchange [Infinite α] [DecidableEq α] (sm:OneGenericOrbit G) (D:Finset α) (a b:α)
    (bFree:¬Alg G D b) (bSmall:Alg G (insert a D) b) : Alg G (insert b D) a := by
  classical
  by_contra aFree
  let R (x y:α) := pairOrbit G D a b x y
  let A := over G (insert a D) b
  let k := Set.ncard A+1
  obtain ⟨Y,within,sz⟩ := (show (over G D b).Infinite from bFree).exists_subset_card_eq k
  have col (y:Y) : {x | ¬R x y.val}.Finite := by
    obtain ⟨g,fg,e⟩ := within y.property
    have E:=pair_row G D b a y.val g fg e
    have same : {x|R x y.val}=g.val '' over G (insert b D) a := by
      rw [←E]; ext x; exact ⟨fun ⟨h,fh,ha,hb⟩=>⟨h,fh,hb,ha⟩,fun ⟨h,fh,hb,ha⟩=>⟨h,fh,ha,hb⟩⟩
    apply ((nongeneric_complement_finite G sm aFree).image g.val).subset
    intro x hx
    refine ⟨g.val.symm x,?_,g.val.apply_symm_apply _⟩
    intro u
    have mem : x∈g.val '' over G (insert b D) a := ⟨g.val.symm x,u,g.val.apply_symm_apply x⟩
    exact hx (show x∈{x|R x y.val} from same.symm ▸ mem)
  let ban := univ.biUnion (fun y:Y=>(col y).toFinset)
  obtain ⟨x,ok⟩ := ban.finite_toSet.infinite_compl.nonempty
  have all (y:Y) : R x y.val := by
    by_contra no; exact ok (mem_biUnion.mpr ⟨y,mem_univ _,(col y).mem_toFinset.mpr no⟩)
  have yn : Y.Nonempty := card_pos.mp (by rw [sz]; exact Nat.succ_pos _)
  obtain ⟨y,hy⟩ := yn
  obtain ⟨g,fg,ha,_⟩ := all ⟨y,hy⟩
  have e := pair_row G D a b x g fg ha
  have sub : (Y:Set α)⊆g.val '' A := by intro v hv; rw [←e]; exact all ⟨v,hv⟩
  have cmp := Set.ncard_le_ncard sub (bSmall.image g.val)
  rw [Set.ncard_coe_finset,Set.ncard_image_of_injective _ g.val.injective,sz] at cmp
  dsimp only [k] at cmp; omega

#print axioms finite_algebraic_closure
#print axioms alg_trans
#print axioms alg_exchange
end KiwiLean.R418.StronglyMinimalAction
```

## `KiwiLean/R418/HereditaryExactRates.lean`

```lean
import KiwiLean.R418.RelativeDecorationSeries
import KiwiLean.R418.OrdinaryRadiiSetRate
import KiwiLean.R418.OrdinaryRadiiLabelled

/-! Sharp genuine rates and oligomorphy for every finite-height action assembled from
real supported local groups and symmetric/recognized shells, even in the absence of
any specified global wreath lift. No assumption on either numerical sequence. -/
namespace KiwiLean.R418
open Filter
open scoped NNReal ENNReal Topology
variable {α : Type*}

theorem omega_partitioned_exact_rates [Infinite α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)}
    (P : OmegaPartitionedAction G) :
    (∀n,Finite (TupleOrbits G α n)) ∧ (∀n,Finite (SetOrbits G α n)) ∧
    Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 0) ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 1) :=
  ⟨(entire_tuple_of_ordinary_radii P.hasOrdinaryRadii).1,set_levels_finite_of_ordinary_radii P.hasOrdinaryRadii,
   tuple_root_limit_of_ordinary_radii P.hasOrdinaryRadii,set_root_limit_of_ordinary_radii P.hasOrdinaryRadii⟩

#print axioms omega_partitioned_exact_rates
end KiwiLean.R418
```

# Separate source-only frontier: NOT declared checked

The following five Lean drafts are preserved to resume intrinsic model classification. No strict receipt is claimed. In the first file the preceding standard-axiom pass flagged one deprecated tactic name; the included fixed source still requires replay.

## `KiwiLean/R418/GenericCorrespondenceGrid.lean` (draft; SHA256 b1630fc2002895d13c24f40a462736499045ffbf72e0c0554d9d4007755bbfbf)

```lean
import KiwiLean.R418.TupleCodingGrowth

/-! A group-free finite rectangle argument for the strongly minimal obstruction.
Cofinitely many domain points, finite forward and inverse fibres, and almost-disjoint
rows give actual singleton cells recognized with *both* directions of the formula. -/
namespace KiwiLean.R418
open Filter Finset
variable {A B C α : Type*}

private theorem many_disjoint_columns [Infinite B] (bad : Finset B) (v : B→Finset C)
    (back : ∀z:C,{y | z∈v y}.Finite) (m:ℕ) :
    ∃S:Finset B,S.card=m ∧ (∀y∈S,y∉bad) ∧ ∀x∈S,∀y∈S,x≠y→Disjoint (v x) (v y) := by
  classical
  induction m with
  | zero => exact ⟨∅,rfl,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨S,card,ok,apart⟩ := ih
    let used := S.biUnion v
    let avoid := used.biUnion (fun z=>(back z).toFinset)
    obtain ⟨t,off⟩ := ((bad∪S∪avoid).finite_toSet.infinite_compl).nonempty
    have bt : t∉bad := fun h=>off (mem_union_left _ (mem_union_left _ h))
    have st : t∉S := fun h=>off (mem_union_left _ (mem_union_right _ h))
    have fresh (x:B) (hx:x∈S) : Disjoint (v t) (v x) := by
      apply disjoint_left.mpr
      intro z ht hz
      exact off (mem_union_right _ (mem_biUnion.mpr ⟨z,mem_biUnion.mpr ⟨x,hx,hz⟩,(back z).mem_toFinset.mpr ht⟩))
    refine ⟨insert t S,(card_insert_of_notMem st).trans (congrArg (·+1) card),?_,?_⟩
    · intro x hx; rcases mem_insert.mp hx with rfl|hs; exact bt; exact ok x hs
    · intro x hx y hy ne
      rcases mem_insert.mp hx with rfl|hs <;> rcases mem_insert.mp hy with rfl|hs'
      · exact (ne rfl).elim
      · exact fresh _ hs'
      · exact (fresh _ hs).symm
      · exact apart x hs y hs' ne

/-- From a concrete family of almost-disjoint finite-valued generic correspondences,
produce one simultaneous honest m×m array, not merely many distinct output values. -/
theorem generic_ternary_rectangle [Infinite B] (R:A→B→C→Prop) (m:ℕ) (rows:Fin m→A)
    (domain : ∀i,{y | ¬∃z,R (rows i) y z}.Finite)
    (forward : ∀i y,{z | R (rows i) y z}.Finite)
    (backward : ∀i z,{y | R (rows i) y z}.Finite)
    (apart : ∀i j,i≠j→{y | ∃z,R (rows i) y z ∧ R (rows j) y z}.Finite) :
    ∃(b:Fin m→B) (out:Fin m×Fin m→C), ∀i j uv,R (rows i) (b j) (out uv) ↔ uv=(i,j) := by
  classical
  let dom := univ.biUnion (fun i=>(domain i).toFinset)
  let overlap (ij:Fin m×Fin m) : Finset B := if ne : ij.1≠ij.2 then (apart ij.1 ij.2 ne).toFinset else ∅
  let bad := dom∪univ.biUnion overlap
  let v (y:B) := univ.biUnion (fun i=>(forward i y).toFinset)
  have into (i:Fin m) {y z} (h:R (rows i) y z) : z∈v y := mem_biUnion.mpr ⟨i,mem_univ _,(forward i y).mem_toFinset.mpr h⟩
  have back (z:C) : {y | z∈v y}.Finite := by
    let forbidden := univ.biUnion (fun i=>(backward i z).toFinset)
    apply forbidden.finite_toSet.subset
    intro y hy
    obtain ⟨i,_,hit⟩ := mem_biUnion.mp hy
    exact mem_biUnion.mpr ⟨i,mem_univ _,(backward i z).mem_toFinset.mpr ((forward i y).mem_toFinset.mp hit)⟩
  obtain ⟨S,sz,good,free⟩ := many_disjoint_columns bad v back m
  let e : Fin m≃S := (Fintype.equivFinOfCardEq (by simpa using sz)).symm
  let b (i:Fin m) := (e i).val
  have ib : Function.Injective b := fun _ _ h=>e.injective (Subtype.ext h)
  have domOK (i j:Fin m) : ∃z,R (rows i) (b j) z := by
    by_contra no
    exact good (b j) (e j).property (mem_union_left _ (mem_biUnion.mpr ⟨i,mem_univ _,(domain i).mem_toFinset.mpr no⟩))
  choose out hits using domOK
  refine ⟨b,Function.uncurry out,?_⟩
  intro i j uv; rcases uv with ⟨u,t⟩
  constructor
  · intro test
    have col : j=t := by
      by_contra ne
      exact disjoint_left.mp (free (b j) (e j).property (b t) (e t).property (fun h=>ne (ib h))) (into i test) (into u (hits u t))
    subst t
    have row : i=u := by
      by_contra ne
      have coll : b j∈overlap (i,u) := by simp only [overlap,dite_eq_left ne,Set.Finite.mem_toFinset]; exact ⟨out u j,test,hits u j⟩
      exact good (b j) (e j).property (mem_union_right _ (mem_biUnion.mpr ⟨(i,u),mem_univ _,coll⟩))
    exact Prod.ext row.symm rfl
  · rintro ⟨⟩; exact hits i j

/-- Actual normalized growth obstruction once one fixed first-order formula recognizes
an almost-disjoint family of generic finite correspondences for every finite row count. -/
theorem generic_correspondence_implies_top [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) {p a b:ℕ} (φ : (actionLanguage G).Formula (GridVariables p a b))
    (params:Fin p→α) (L:A→Fin a→α) (U:B→Fin b→α) (includeCell:C→α) [Infinite B]
    (R:A→B→C→Prop) (recognizes : ∀x y z,φ.Realize (gridTuple params (L x) (U y) (includeCell z)) ↔ R x y z)
    (can : ∀m,∃r:Fin m→A,(∀i,{y | ¬∃z,R (r i) y z}.Finite) ∧
       (∀i y,{z | R (r i) y z}.Finite) ∧ (∀i z,{y | R (r i) y z}.Finite) ∧
       (∀i j,i≠j→{y | ∃z,R (r i) y z ∧ R (r j) y z}.Finite)) :
    liminf (rootRate (tupleOrbitSeq G α)) atTop=⊤ := by
  apply formula_grids_liminf_top G oligo φ
  intro m
  obtain ⟨r,d,f,bk,ap⟩ := can m
  obtain ⟨s,o,dets⟩ := generic_ternary_rectangle R m r d f bk ap
  exact ⟨⟨params,L∘r,U∘s,includeCell∘o,fun i j t=>(recognizes _ _ _).trans (dets i j t)⟩⟩

#print axioms generic_ternary_rectangle
#print axioms generic_correspondence_implies_top
end KiwiLean.R418
```

## `KiwiLean/R418/StronglyMinimalTransport.lean` (draft; SHA256 40b5d25c859047aa8f2d8eb1e659d283b4c2631845cb6501620df138bf5bb7bf)

```lean
import KiwiLean.R418.StronglyMinimalOrbitGeometry

/-! Equivariant finite-base algebraicity and an arbitrary finite sample of pairwise
independent genuine generic points. All witnesses live in the original action. -/
namespace KiwiLean.R418.StronglyMinimalAction
open Finset
variable {α : Type*} (G : Subgroup (Equiv.Perm α))

theorem fixes_base_map (D : Finset α) (g h:G) (move:Fixes G D h) :
    Fixes G (D.map g.val.toEmbedding) (g*h*g⁻¹) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
  change g.val (h.val (g.val.symm (g.val x)))=g.val x
  rw [g.val.symm_apply_apply,move x hx]

theorem over_map (D : Finset α) (g:G) (x:α) :
    over G (D.map g.val.toEmbedding) (g.val x)=g.val '' over G D x := by
  ext y
  constructor
  · rintro ⟨h,fh,e⟩
    refine ⟨g.val.symm y,⟨g⁻¹*h*g,?_,congrArg g.val.symm e⟩,g.val.apply_symm_apply _⟩
    intro b hb
    have s := fh (g.val b) (mem_map_of_mem g.val.toEmbedding hb)
    exact g.val.symm_apply_eq.mpr s
  · rintro ⟨v,⟨h,fh,rfl⟩,rfl⟩
    refine ⟨g*h*g⁻¹,fixes_base_map G D g h fh,?_⟩
    change g.val (h.val (g.val.symm (g.val x)))=g.val (h.val x); rw [g.val.symm_apply_apply]

theorem alg_map (D : Finset α) (g:G) (x:α) :
    Alg G (D.map g.val.toEmbedding) (g.val x) ↔ Alg G D x := by
  unfold Alg; rw [over_map]; exact Set.finite_image_iff g.val.injective.injOn

theorem map_fixed (D : Finset α) (g:G) (fg:Fixes G D g) : D.map g.val.toEmbedding=D := by
  ext x
  constructor
  · rintro h; obtain ⟨a,ha,e⟩ := mem_map.mp h; have eq : a=x := (fg a ha).symm.trans e; exact eq ▸ ha
  · intro hx; exact mem_map.mpr ⟨x,hx,fg x hx⟩

theorem alg_transport_one [DecidableEq α] (D : Finset α) (g:G) (fg:Fixes G D g) (a x:α) :
    Alg G (insert (g.val a) D) (g.val x) ↔ Alg G (insert a D) x := by
  have t := alg_map G (insert a D) g x
  simpa only [Finset.map_insert,map_fixed G D g fg] using t

theorem alg_transport_two [DecidableEq α] (D : Finset α) (g:G) (fg:Fixes G D g) (a b x:α) :
    Alg G (insert (g.val a) (insert (g.val b) D)) (g.val x) ↔ Alg G (insert a (insert b D)) x := by
  have t := alg_map G (insert a (insert b D)) g x
  simpa only [Finset.map_insert,map_fixed G D g fg] using t

/-- Arbitrarily many generic row positions that remain pairwise independent over D.
The reverse inequality when inserting a fresh row is genuine exchange. -/
theorem generic_rows [Infinite α] [DecidableEq α] (sm:OneGenericOrbit G) (D:Finset α) (m:ℕ) :
    ∃r:Fin m→α,(∀i,¬Alg G D (r i)) ∧ ∀i j,i≠j→¬Alg G (insert (r i) D) (r j) := by
  classical
  have build (n:ℕ) : ∃S:Finset α,S.card=n ∧ (∀x∈S,¬Alg G D x) ∧
      ∀x∈S,∀y∈S,x≠y→¬Alg G (insert x D) y := by
    induction n with
    | zero => exact ⟨∅,rfl,by simp,by simp⟩
    | succ n ih =>
      obtain ⟨S,sz,generic,ind⟩ := ih
      let E := (finite_algebraic_closure G sm D).toFinset∪S.biUnion (fun x=>(finite_algebraic_closure G sm (insert x D)).toFinset)
      obtain ⟨t,off⟩ := E.finite_toSet.infinite_compl.nonempty
      have gt : ¬Alg G D t := fun h=>off (mem_union_left _ ((finite_algebraic_closure G sm D).mem_toFinset.mpr h))
      have rel (x) (hx:x∈S) : ¬Alg G (insert x D) t := fun a=>off (mem_union_right _ (mem_biUnion.mpr
        ⟨x,hx,(finite_algebraic_closure G sm (insert x D)).mem_toFinset.mpr a⟩))
      have nt : t∉S := fun tS=>rel t tS (alg_base G (mem_insert_self _ _))
      refine ⟨insert t S,(card_insert_of_notMem nt).trans (congrArg (·+1) sz),?_,?_⟩
      · intro x hx; rcases mem_insert.mp hx with rfl|hs; exact gt; exact generic x hs
      · intro x hx y hy ne
        rcases mem_insert.mp hx with rfl|hs <;> rcases mem_insert.mp hy with rfl|hs'
        · exact (ne rfl).elim
        · exact fun a=>rel y hs' (alg_exchange G sm D t y (generic y hs') a)
        · exact rel x hs
        · exact ind x hs y hs' ne
  obtain ⟨S,sz,free,ind⟩ := build m
  let e : Fin m≃S := (Fintype.equivFinOfCardEq (by simpa using sz)).symm
  exact ⟨fun i=>(e i).val,fun i=>free _ (e i).property,fun i j ne=>ind _ (e i).property _ (e j).property
    (fun h=>ne (e.injective (Subtype.ext h)))⟩

#print axioms alg_transport_two
#print axioms generic_rows
end KiwiLean.R418.StronglyMinimalAction
```

## `KiwiLean/R418/StronglyMinimalCircuits.lean` (draft; SHA256 792e53a18cdade33418e2ea5eb5db023408b9af5bdfc5bda962b75d0b29adf1b)

```lean
import KiwiLean.R418.StronglyMinimalTransport
import KiwiLean.R418.GenericCorrespondenceGrid

/-! A true strongly minimal algebraic circuit over an arbitrary named base produces
one fixed canonical ternary formula coding arbitrarily large rectangular arrays.
Thus finite lower normalized growth forces disintegrated real algebraic closure,
not merely a finite number of pair orbits. -/
namespace KiwiLean.R418.StronglyMinimalAction
open Filter Finset
variable {α : Type*} (G : Subgroup (Equiv.Perm α))

def triple (D:Finset α) (a b z x y t:α) := ∃g:G,Fixes G D g ∧ g.val a=x ∧ g.val b=y ∧ g.val z=t

private theorem triple_formula (D:Finset α) (a b z:α) :
    ∃ (p:ℕ) (u:Fin p→α) (φ:(actionLanguage G).Formula (GridVariables p 1 1)),∀x y t,
      φ.Realize (gridTuple u (fun _=>x) (fun _=>y) t) ↔ triple G D a b z x y t := by
  classical
  let e:=Fintype.equivFin D
  let u : Fin (Fintype.card D)→α := fun i=>(e.symm i).val
  let v:=gridTuple u (fun _:Fin 1=>a) (fun _:Fin 1=>b) z
  refine ⟨_,u,orbitAtom G v,?_⟩
  intro x y t; rw [realize_orbitAtom]
  constructor
  · rintro ⟨g,hg,_,move⟩
    refine ⟨⟨g,hg⟩,?_,move (.inr (.inl 0)),move (.inr (.inr (.inl 0))),move (.inr (.inr (.inr ())))⟩
    intro v hv; have h:=move (.inl (e ⟨v,hv⟩)); change g (u (e ⟨v,hv⟩))=u (e ⟨v,hv⟩) at h
    simpa [u] using h
  · rintro ⟨g,fg,ha,hb,hz⟩
    refine ⟨g.val,g.property,by simp,?_⟩
    rintro (d|i|j|_); exact fg _ (e.symm d).property; exact ha; exact hb; exact hz

/-- Genuine circuit ⇒ quotient-independent explosion of both finite coloured arrays
and the complete normalized *labelled* lower growth. -/
theorem ternary_circuit_implies_top [Infinite α] [DecidableEq α] (oligo:∀n,Finite (TupleOrbits G α n))
    (sm:OneGenericOrbit G) (D:Finset α) (a b z:α) (a0:¬Alg G D a) (b0:¬Alg G (insert a D) b)
    (za:¬Alg G (insert a D) z) (zb:¬Alg G (insert b D) z) (dep:Alg G (insert a (insert b D)) z) :
    liminf (rootRate (tupleOrbitSeq G α)) atTop=⊤ := by
  classical
  let R:=triple G D a b z
  have da : Alg G (insert z (insert b D)) a := alg_exchange G sm (insert b D) a z zb dep
  have db : Alg G (insert z (insert a D)) b := alg_exchange G sm (insert a D) b z za (by simpa only [Finset.insert_comm b a] using dep)
  have forward {x y t} (h:R x y t) : Alg G (insert x (insert y D)) t := by
    obtain ⟨g,fg,rfl,rfl,rfl⟩ := h; exact (alg_transport_two G D g fg a b z).mpr dep
  have right {x y t} (h:R x y t) : Alg G (insert t (insert x D)) y := by
    obtain ⟨g,fg,rfl,rfl,rfl⟩ := h; exact (alg_transport_two G D g fg z a b).mpr db
  have left {x y t} (h:R x y t) : Alg G (insert t (insert y D)) x := by
    obtain ⟨g,fg,rfl,rfl,rfl⟩ := h; exact (alg_transport_two G D g fg z b a).mpr da
  obtain ⟨p,u,φ,recognize⟩ := triple_formula G D a b z
  apply generic_correspondence_implies_top G oligo φ u (fun x _=>x) (fun y _=>y) id R recognize
  intro m
  obtain ⟨r,gen,ind⟩ := generic_rows G sm D m
  refine ⟨r,?_,fun i y=>(finite_algebraic_closure G sm _).subset (fun _ yes=>forward yes),
    fun i t=>(finite_algebraic_closure G sm _).subset (fun _ yes=>right yes),?_⟩
  · intro i
    apply (finite_algebraic_closure G sm (insert (r i) D)).subset
    intro y no; by_contra free
    obtain ⟨g,fg,ga⟩ := generic_pair_match G sm a0 (gen i)
    have gb : ¬Alg G (insert (r i) D) (g.val b) := by rw [←ga]; exact (alg_transport_one G D g fg a b).not.mpr b0
    obtain ⟨h,fh,hb⟩ := generic_pair_match G sm gb free
    refine no ⟨(h*g).val z,h*g,fixes_mul G (fixes_of_subset G fh (subset_insert _ _)) fg,?_,hb,rfl⟩
    exact (congrArg h.val ga).trans (fh _ (mem_insert_self _ _))
  · intro i j ij
    apply (finite_algebraic_closure G sm (insert (r j) (insert (r i) D))).subset
    rintro y ⟨t,t1,t2⟩
    have tdep : Alg G (insert y (insert (r i) D)) t := by simpa only [Finset.insert_comm y (r i)] using forward t1
    have use : Alg G (insert t (insert y (insert (r i) D))) (r j) := alg_mono G (by
      intro d hd; simp only [mem_insert] at hd ⊢; tauto) (left t2)
    exact alg_exchange G sm (insert (r i) D) y (r j) (ind i j ij) (alg_trans G tdep use)

/-- Binary elimination of all genuine circuit dependencies, with arbitrary named
parameters in the base and without assuming a matroid or algebraic exchange as input. -/
theorem no_two_point_dependence [Infinite α] [DecidableEq α] (oligo:∀n,Finite (TupleOrbits G α n))
    (sm:OneGenericOrbit G) (finite:liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤)
    (D:Finset α) (a b z:α) (h:Alg G (insert a (insert b D)) z) : Alg G (insert a D) z ∨ Alg G (insert b D) z := by
  by_contra! no
  have a0 : ¬Alg G D a := fun e=>no.2 (alg_trans G (alg_mono G (subset_insert _ _) e) h)
  have b0 : ¬Alg G (insert a D) b := fun e=>no.1 (alg_trans G e (by simpa only [Finset.insert_comm b a] using h))
  exact finite (ternary_circuit_implies_top G oligo sm D a b z a0 b0 no.1 no.2 h)

/-- Under finite lower normalised growth, algebraicity over *any* finite set is
already unary (or algebraicity over the empty set). -/
theorem finite_rate_disintegrated [Infinite α] [DecidableEq α] (oligo:∀n,Finite (TupleOrbits G α n))
    (sm:OneGenericOrbit G) (finite:liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤)
    (D:Finset α) (z:α) (h:Alg G D z) : Alg G ∅ z ∨ ∃x∈D,Alg G {x} z := by
  classical
  have thin (S:Finset α) : ∀a:α, Alg G (insert a S) z → Alg G {a} z ∨ ∃b∈S,Alg G {b} z := by
    induction S using Finset.induction_on with
    | empty => intro a e; exact Or.inl (by simpa using e)
    | @insert b S _ ih =>
      intro a use
      rcases no_two_point_dependence G oligo sm finite S a b z use with u|u
      · rcases ih a u with yes|⟨x,hx,yes⟩; exact Or.inl yes; exact Or.inr ⟨x,mem_insert_of_mem hx,yes⟩
      · rcases ih b u with yes|⟨x,hx,yes⟩; exact Or.inr ⟨b,mem_insert_self _ _,yes⟩; exact Or.inr ⟨x,mem_insert_of_mem hx,yes⟩
  by_cases e:D=∅
  · exact Or.inl (e ▸ h)
  · obtain ⟨a,ha⟩ := Finset.nonempty_iff_ne_empty.mpr e
    have w : insert a (D.erase a)=D := insert_erase ha
    rcases thin (D.erase a) a (w ▸ h) with u|⟨b,hb,u⟩
    · exact Or.inr ⟨a,ha,u⟩
    · exact Or.inr ⟨b,(mem_erase.mp hb).2,u⟩

#print axioms ternary_circuit_implies_top
#print axioms finite_rate_disintegrated
end KiwiLean.R418.StronglyMinimalAction
```

## `KiwiLean/R418/StronglyMinimalCanonical.lean` (draft; SHA256 8cc13e1dac38b71a1d3cb8e6a339fadd92086703ed3d770e2d1bf5b73b38247c)

```lean
import KiwiLean.R418.StronglyMinimalOrbitGeometry

/-! Logical strong minimality on the canonical structure is not an implicit action
axiom. Finite named singleton-orbit types, each defined by one genuine orbit atom,
show that ordinary finite/cofinite definability supplies the cofinite orbit used
in the algebraic geometry arguments. -/
namespace KiwiLean.R418.StronglyMinimalAction
open Finset
variable {α : Type*} (G : Subgroup (Equiv.Perm α))

def FiniteCofiniteUnary : Prop := ∀(p:ℕ) (u:Fin p→α) (φ:(actionLanguage G).Formula (Fin p ⊕ Fin 1)),
  let U := {x : α | φ.Realize (Sum.elim u (fun _:Fin 1=>x))}; U.Finite ∨ Uᶜ.Finite

/-- The first-order finite/cofinite assumption is checked with all real named tuples.
Oligomorphy supplies an infinite singleton orbit over each base; its complement is
then genuinely finite by unary definability. -/
theorem oneGenericOrbit_of_unary [Infinite α] (oligo:∀n,Finite (TupleOrbits G α n))
    (logical:FiniteCofiniteUnary G) : OneGenericOrbit G := by
  classical
  intro D
  let e:=Fintype.equivFin D
  let u : Fin (Fintype.card D)→α := fun i=>(e.symm i).val
  have allD : parameterEntries u=D := by
    ext x; constructor
    · intro hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact (e.symm i).property
    · intro hx
      have z := mem_image_of_mem u (mem_univ (e ⟨x,hx⟩)); simpa [u,parameterEntries] using z
  let O := Quotient (namedTupleSetoid G u (Fin 1))
  let : Finite O := finite_named_orbits G u (Fin 1) oligo
  let q (x:α) : O := Quotient.mk _ (fun _=>x)
  have orbit (x y:α) : q x=q y ↔ y∈over G D x := by
    constructor
    · intro h
      obtain ⟨g,hg,fg,move⟩ := Quotient.exact h
      exact ⟨⟨g,hg⟩,fun v hv=>fg v (allD ▸ hv),move 0⟩
    · rintro ⟨g,fg,move⟩
      exact Quotient.sound ⟨g.val,g.property,fun v hv=>fg v (allD ▸ hv),fun _=>move⟩
  have existsInfinite : ∃o:O,{x:α |q x=o}.Infinite := by
    by_contra! h
    have U := Set.finite_iUnion h
    exact Set.infinite_univ (U.subset (fun x _=>Set.mem_iUnion.mpr ⟨q x,rfl⟩))
  obtain ⟨o,large⟩ := existsInfinite
  obtain ⟨a,atA⟩ := large.nonempty
  let v : Fin 1→α := fun _=>a
  let φ := orbitAtom G (Sum.elim u v)
  have defin : {x:α | φ.Realize (Sum.elim u (fun _:Fin 1=>x))}={x:α |q x=o} := by
    ext x
    change (orbitAtom G (Sum.elim u v)).Realize _ ↔ q x=o
    rw [realize_orbitAtom,match_after_naming,←atA]
    exact ⟨fun h=>(Quotient.sound h).symm,fun h=>Quotient.exact h.symm⟩
  rcases logical _ u φ with yes|yes
  · exact (large (defin ▸ yes)).elim
  · have small : {x:α |q x=o}ᶜ.Finite := defin ▸ yes
    refine ⟨small.toFinset,?_⟩
    intro x hx y hy; apply (orbit x y).mp
    have xx : q x=o := by_contra (fun he=>hx (small.mem_toFinset.mpr he))
    have yy : q y=o := by_contra (fun he=>hy (small.mem_toFinset.mpr he))
    exact xx.trans yy.symm

#print axioms oneGenericOrbit_of_unary
end KiwiLean.R418.StronglyMinimalAction
```

## `KiwiLean/R418/StronglyMinimalBlockCover.lean` (draft; SHA256 41b9ff80981af07a74c5972db47cc8dfe48189f22851381a2286bed0bf045d28)

```lean
import KiwiLean.R418.StronglyMinimalDisintegrated
import KiwiLean.R418.FiniteTranspositionQuotient
import KiwiLean.R418.InvariantQuotientOligomorphy

/-! A disintegrated strongly minimal action is an actual bounded finite cover of
an almost-symmetric base: after quotienting mutual algebraicity, every transposition
outside a finite exceptional set belongs to the closed induced action. No stationarity,
choice of coherent block lifts or coordinatization of the original action is assumed. -/
namespace KiwiLean.R418
open Finset Filter OmegaShell IntrinsicAlgebraicity
open scoped NNReal ENNReal Topology
namespace StronglyMinimalAction
universe u
variable {α:Type u} [DecidableEq α] (G:Subgroup (Equiv.Perm α))

theorem singleton_alg_iff (a z:α) : Alg G {a} z ↔ Algebraic G a z := by
  rw [←finite_stabilizer_orbit_iff,←singleton_over]; rfl

/-- The non-algebraic real points in different mutual-algebraicity classes remain
in the unique generic orbit over representatives of all the named *other* classes. -/
theorem interalgebraic_base_generic_transports [Infinite α] (sm:OneGenericOrbit G)
    (span:∀D:Finset α,∀z:α,Alg G D z → Alg G ∅ z ∨ ∃a∈D,Alg G {a} z) :
    let C:=interalgebraicBlocks G; let B:=Quotient C.val; let Q:=finiteAgreementClosure (classAction C).range
    ∃E:Finset B,∀S:Finset B,∀x∉S,x∉E→∀y∉S,y∉E→∃q:Q,(∀v∈S,q.val v=v) ∧ q.val x=y := by
  classical
  let C:=interalgebraicBlocks G
  let B:=Quotient C.val
  let π:=Quotient.mk C.val
  let ρ:=classAction C
  let Q:=finiteAgreementClosure ρ.range
  let A:=(finite_algebraic_closure G sm ∅).toFinset
  let E:=A.image π
  change ∃E:Finset B,∀S:Finset B,∀x∉S,x∉E→∀y∉S,y∉E→∃q:Q,(∀v∈S,q.val v=v) ∧ q.val x=y
  refine ⟨E,?_⟩
  intro S x xs xe y ys ye
  let D:=S.image Quotient.out
  have free (b:B) (bs:b∉S) (be:b∉E) : ¬Alg G D b.out := by
    have no : ¬Alg G ∅ b.out := by
      intro h; exact be (b.out_eq ▸ mem_image_of_mem π ((finite_algebraic_closure G sm ∅).mem_toFinset.mpr h))
    intro alg
    rcases span D b.out alg with h|⟨a,ha,dep⟩
    · exact no h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp ha
    have rev : Alg G {b.out} c.out := by
      simpa only [Finset.insert_empty_eq] using alg_exchange G sm ∅ c.out b.out no (by simpa only [Finset.insert_empty_eq] using dep)
    have eq : c=b := c.out_eq.symm.trans ((Quotient.sound (show C.val.r c.out b.out from
      ⟨(singleton_alg_iff G _ _).mp dep,(singleton_alg_iff G _ _).mp rev⟩)).trans b.out_eq)
    exact bs (eq ▸ hc)
  obtain ⟨g,fg,move⟩ := generic_pair_match G sm (free x xs xe) (free y ys ye)
  let q:Q:=⟨ρ g,le_finiteAgreementClosure _ ⟨g,rfl⟩⟩
  have send (b:B): q.val b=π (g.val b.out) := congrArg q.val b.out_eq.symm
  exact ⟨q,fun b hb=>(send b).trans ((congrArg π (fg _ (mem_image_of_mem Quotient.out hb))).trans b.out_eq),
    (send x).trans ((congrArg π move).trans y.out_eq)⟩

omit [DecidableEq α] in
/-- On any countable domain, fixing finitely many exceptions and leaving everything
else free is a genuine cellular index action. The exceptions need not be G-invariant. -/
theorem cellular_of_cofinite_transports [Countable α] (closed:finiteAgreementClosure G=G) (E:Finset α)
    (gen:∀S:Finset α,∀x∉S,x∉E→∀y∉S,y∉E→∃q:G,(∀v∈S,q.val v=v) ∧ q.val x=y) : CellularGenerated G := by
  classical
  let tag (x:α) : Option E := if ex:x∈E then some ⟨x,ex⟩ else none
  apply IntrinsicTranspositions.finite_full_block_group_generated tag G
  intro p same
  apply (show finiteAgreementClosure G≤G from closed.le)
  intro S
  let D:=Setoid.ker tag
  have steps {x y:α} (eq:D.r x y) : Equiv.swap x y∈G := by
    change tag x=tag y at eq
    by_cases ex:x∈E
    · by_cases ey:y∈E
      · have val : (⟨x,ex⟩:E)=⟨y,ey⟩ := by simpa only [tag,dite_eq_left ex,dite_eq_left ey,Option.some.injEq] using eq
        obtain rfl:=congrArg Subtype.val val; rw [Equiv.swap_self]; exact G.one_mem
      · simp only [tag,dite_eq_left ex,dite_eq_right ey] at eq; contradiction
    · by_cases ey:y∈E
      · simp only [tag,dite_eq_right ex,dite_eq_left ey] at eq; contradiction
      · exact point_swap_of_generic_transports G closed E gen ex ey
  obtain ⟨q,_,h⟩:=IntrinsicTranspositions.interpolate G D (fun {_ _} k=>steps k) p same S
  exact ⟨q.val,q.property,h⟩

/-- Countable structural theorem: disintegrated finite real closures suffice for both
sharp original rates, without an external classification of any kind. -/
theorem countable_disintegrated_both_rates [Countable α] [Infinite α] (oligo:∀n,Finite (TupleOrbits G α n))
    (sm:OneGenericOrbit G) (span:∀D:Finset α,∀z:α,Alg G D z → Alg G ∅ z ∨ ∃a∈D,Alg G {a} z) :
    Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 0) ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 1) := by
  classical
  let C:=interalgebraicBlocks G
  let π:=Quotient.mk C.val
  let ρ:=classAction C
  let Q:=finiteAgreementClosure ρ.range
  obtain ⟨E,gen⟩:=interalgebraic_base_generic_transports G sm span
  have cellular:CellularGenerated Q:=cellular_of_cofinite_transports Q (finiteAgreementClosure_idempotent _) E gen
  obtain ⟨S,cover⟩:=actual_quotient_representatives C oligo
  obtain ⟨d,hd⟩:=uniform_finite_fibres_of_representatives G π ρ (fun _ _=>rfl) ⟨S,cover⟩ (finite_interalgebraic_classes G oligo)
  exact (bounded_cover_both_rates G π ρ (fun _ _=>rfl) d (fun c=>(hd c).some) cellular).2

#print axioms interalgebraic_base_generic_transports
#print axioms cellular_of_cofinite_transports
#print axioms countable_disintegrated_both_rates
end StronglyMinimalAction
end KiwiLean.R418
```
