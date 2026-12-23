# R418: actual patch contact, canonical omega-categoricity, elementary-model transfers, and sharp cellular rates

Strict intermediate results for R418. These do not assert either complete Cameron root limit. Restore each fenced source to the indicated `formalization/`-relative path with its final newline. The logs are produced by Lean v4.35.0 using `-j1 -DwarningAsError=true --error=hasSorry` and record the exact `.lean` and `.olean` SHA-256. The given files use the existing pinned project imports.

## `KiwiLean/R418/PersistentProfile.lean`

```lean
import KiwiLean.R418.SingletonCutBase
import KiwiLean.R418.PatchCut

/-! Persistent named cuts have two nonempty sides and a genuine residual break. Shared
by the finite anchored-bank construction and the independent contact-thinning argument. -/
namespace KiwiLean.R418
open Finset
variable {ι α : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

theorem SplitProfile.sides {I : ι → α} {y : α} (C : SplitProfile G I y) (hy : y ∈ PersistentPatch G I) :
    C.L.Nonempty ∧ C.R.Nonempty ∧ ¬OrbitIndiscernibleOn G I (C.L ∪ C.R) {y} := by
  classical
  have fail := hy C.omitted.toFinset
  rw [Set.Finite.coe_toFinset,compl_compl] at fail
  refine ⟨?_,?_,fail⟩
  · by_contra h
    have he := Set.not_nonempty_iff_eq_empty.mp h
    apply fail; intro n p q hp hq
    apply C.same _ _ _ hp hq
    simp [leftCount,he]
  · by_contra h
    apply fail; intro n p q hp hq
    apply C.same _ _ _ hp hq
    have H (f : Fin n ↪o ι) (hf : ∀ j, f j ∈ C.L ∪ C.R) : leftCount C.L f = n := by
      have sub (x : ι) (hx : x ∈ indexBlock f) : x ∈ C.L := by
        obtain ⟨j,_,rfl⟩ := mem_map.mp hx; exact (hf j).resolve_right (fun HH => h ⟨_,HH⟩)
      rw [leftCount,Finset.filter_true_of_mem sub,indexBlock_card]
    rw [H p hp,H q hq]

#print axioms SplitProfile.sides
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:33:34Z
867ae176d2e64ee52d73517ae1f8e6fb286432589bcdc9953ca178e92250a414  KiwiLean/R418/PersistentProfile.lean
'KiwiLean.R418.SplitProfile.sides' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:33:36Z
867ae176d2e64ee52d73517ae1f8e6fb286432589bcdc9953ca178e92250a414  KiwiLean/R418/PersistentProfile.lean
57d7a2bf9ab33bc8f53c085f0618fc6c88097dfbe73849fb44a39f3b7adbfad6  .lake/build/lib/lean/KiwiLean/R418/PersistentProfile.olean
```

## `KiwiLean/R418/ContactRows.lean`

```lean
import KiwiLean.R418.ContactThinning
import KiwiLean.R418.RobustCut
import Mathlib.Data.Finset.Image

/-! From singleton exceptions on the opposite sequence to two disjoint
infinite row families with **no** surviving exceptional incidence. -/
namespace KiwiLean.R418

open Finset

private noncomputable def targetRow {α : Type*} (p : ℕ × Fin 2 ↪ α) (e : Option α) (defaultRow : ℕ) : ℕ := by
  classical exact if h : ∃ z, some (p z) = e then h.choose.1 else defaultRow

private theorem targetRow_of_eq {α : Type*} (p : ℕ × Fin 2 ↪ α) {e : Option α}
    {j : ℕ} {d : Fin 2} (he : e = some (p (j,d))) (i : ℕ) : targetRow p e i = j := by
  classical
  have h : ∃ z, some (p z) = e := ⟨(j,d),he.symm⟩
  rw [targetRow,dite_eq_left h]
  exact congrArg Prod.fst (p.injective (Option.some.inj (h.choose_spec.trans he)))

/-- The images of all the even and all the odd input positions of a single
injection into an infinite natural set give two infinite disjoint parts. -/
theorem split_infinite_rows {U : Set ℕ} (hU : U.Infinite) :
    ∃ T S : Set ℕ, T ⊆ U ∧ S ⊆ U ∧ T.Infinite ∧ S.Infinite ∧ Disjoint T S := by
  classical
  let : Infinite U := hU.to_subtype
  let e := (Infinite.natEmbedding U).trans (Function.Embedding.subtype (· ∈ U))
  let a (n : ℕ) := e (2*n)
  let b (n : ℕ) := e (2*n+1)
  have ai : Function.Injective a := fun _ _ H => by have := e.injective H; omega
  have bi : Function.Injective b := fun _ _ H => by have := e.injective H; omega
  refine ⟨Set.range a,Set.range b,?_,?_,Set.infinite_range_of_injective ai,Set.infinite_range_of_injective bi,?_⟩
  · rintro _ ⟨n,rfl⟩; exact (Infinite.natEmbedding U (2*n)).property
  · rintro _ ⟨n,rfl⟩; exact (Infinite.natEmbedding U (2*n+1)).property
  · apply Set.disjoint_left.mpr
    rintro _ ⟨n,rfl⟩ ⟨m,hm⟩; have := e.injective hm; omega

/-- Each row contains exactly two terms of each original sequence, one on
each side of its cut. An entry may designate at most one exception in the
other sequence. Infinite thinning removes *all* inter-family exceptions,
even if infinitely many sources designate a fixed target. -/
theorem mutually_exception_free_rows {α β : Type*} (a : ℕ × Fin 2 ↪ α) (b : ℕ × Fin 2 ↪ β)
    (A : ℕ × Fin 2 → Option β) (B : ℕ × Fin 2 → Option α) :
    ∃ T S : Set ℕ, T.Infinite ∧ S.Infinite ∧ Disjoint T S ∧
      ∀ i ∈ T, ∀ j ∈ S, ∀ c d, A (i,c) ≠ some (b (j,d)) ∧ B (j,d) ≠ some (a (i,c)) := by
  classical
  let outA (i : ℕ) (c : Fin 2) := targetRow b (A (i,c)) i
  let outB (i : ℕ) (c : Fin 2) := targetRow a (B (i,c)) i
  let bad (i : ℕ) := univ.image (outA i) ∪ univ.image (outB i)
  have bound (i : ℕ) : (bad i).card ≤ 4 := calc
    _ ≤ (univ.image (outA i)).card + (univ.image (outB i)).card := card_union_le ..
    _ ≤ (univ : Finset (Fin 2)).card + (univ : Finset (Fin 2)).card :=
      Nat.add_le_add card_image_le card_image_le
    _ = _ := by simp
  obtain ⟨U,_,hU,free⟩ := bounded_designation_thinning 4 Set.univ Set.infinite_univ bad (fun i _ => bound i)
  obtain ⟨T,S,hT,hS,iT,iS,ds⟩ := split_infinite_rows hU
  refine ⟨T,S,iT,iS,ds,?_⟩
  intro i hi j hj c d
  have ne : i ≠ j := fun H => (Set.disjoint_left.mp ds) (H ▸ hi) hj
  constructor
  · intro H; apply free i (hT hi) j (hS hj) ne
    rw [← targetRow_of_eq b H i]; exact mem_union_left _ (mem_image_of_mem (outA i) (mem_univ c))
  · intro H; apply free j (hS hj) i (hT hi) ne.symm
    rw [← targetRow_of_eq a H j]; exact mem_union_right _ (mem_image_of_mem (outB j) (mem_univ d))

/-- The same data point still breaks a selected subsequence retaining
infinitely many indices on *each* side: both adjacent counts are again
realized on that genuinely smaller sequence. -/
theorem cut_break_on_thinning {ι α : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}
    (I : ι → α) (y : α) (J L T : Set ι) (hT : T ⊆ J) (left : (T ∩ L).Infinite)
    (right : (T \ L).Infinite) {n : ℕ} (r : Fin n)
    (witness : ∀ p q : Fin n ↪o ι, (∀ j, p j ∈ J) → (∀ j, q j ∈ J) →
       leftCount L p = r.val → leftCount L q = r.val+1 → ¬MatchOrbit G {y} (I ∘ p) (I ∘ q)) :
    ¬OrbitIndiscernibleOn G I T {y} := by
  obtain ⟨p,hp,cp⟩ := realize_left_count T L left right r.isLt.le
  obtain ⟨q,hq,cq⟩ := realize_left_count T L left right r.isLt
  exact fun H => witness p q (fun j => hT (hp j)) (fun j => hT (hq j)) cp cq (H n p q hp hq)

#print axioms mutually_exception_free_rows
#print axioms cut_break_on_thinning
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:33:43Z
0aabcec4019abc1eb59258b5c2130e122b87fc2799993b84f722bb729e675742  KiwiLean/R418/ContactRows.lean
'KiwiLean.R418.mutually_exception_free_rows' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.cut_break_on_thinning' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:33:45Z
0aabcec4019abc1eb59258b5c2130e122b87fc2799993b84f722bb729e675742  KiwiLean/R418/ContactRows.lean
bb91171b2c709865d06405f1b081b13539cb074dcd8f63fd7e53f717ef90ee47  .lake/build/lib/lean/KiwiLean/R418/ContactRows.olean
```

## `KiwiLean/R418/ContactReservoir.lean`

```lean
import KiwiLean.R418.SingletonCriteriaBase
import KiwiLean.R418.ContactRows
import Mathlib.Order.Interval.Finset.Nat

/-! Opposite-side rows which exhaust neither end of their index order. -/
namespace KiwiLean.R418

open Finset
variable {ι : Type*} [LinearOrder ι]

/-- The selected indices in a two-column family of rows. -/
def rowDomain (a : ℕ × Fin 2 ↪ ι) (T : Set ℕ) : Set ι :=
  {x | ∃ i ∈ T, ∃ c, a (i,c) = x}

structure CutRows (ι : Type*) [LinearOrder ι] (L R : Set ι) (E : Finset ι) where
  pos : ℕ × Fin 2 ↪ ι
  down : StrictAnti (fun i => pos (i,0))
  up : StrictMono (fun i => pos (i,1))
  allLeft : ∀ i, pos (i,0) ∈ L
  allRight : ∀ i, pos (i,1) ∈ R
  separated : ∀ i j, pos (i,0) < pos (j,1)
  avoid : ∀ i c, pos (i,c) ∉ E

/-- Choose decreasing left terms and increasing right terms in the actual
index order, avoiding both finite directional contacts. No countability
or density assumption on the index order is needed here. -/
noncomputable def cutRows [NoMinOrder ι] [NoMaxOrder ι] (L R : Set ι)
    (lower : IsLowerSet L) (upper : IsUpperSet R) (hL : L.Nonempty) (hR : R.Nonempty)
    (E : Finset ι) : CutRows ι L R E := by
  classical
  let l := hL.choose
  let r := hR.choose
  let P := insert l (insert r E)
  have Pn : P.Nonempty := ⟨l,mem_insert_self ..⟩
  let u := P.min' Pn
  let v := P.max' Pn
  choose down hdown using (fun a : ι => exists_lt a)
  choose up hup using (fun a : ι => exists_gt a)
  let a (n : ℕ) := down^[n] (down u)
  let b (n : ℕ) := up^[n] (up v)
  have ha : StrictAnti a := strictAnti_nat_of_succ_lt (fun n => by
    change down^[n+1] (down u) < a n
    rw [Function.iterate_succ_apply']; exact hdown (a n))
  have hb : StrictMono b := strictMono_nat_of_lt_succ (fun n => by
    change b n < up^[n+1] (up v)
    rw [Function.iterate_succ_apply']; exact hup (b n))
  have alu n : a n < u := (ha.antitone (Nat.zero_le n)).trans_lt (hdown u)
  have bvl n : v < b n := (hup v).trans_le (hb.monotone (Nat.zero_le n))
  have uv : u ≤ v := (P.min'_le l (mem_insert_self ..)).trans (P.le_max' l (mem_insert_self ..))
  have cross i j : a i < b j := ((alu i).trans_le uv).trans (bvl j)
  let f (z : ℕ × Fin 2) := if z.2 = 0 then a z.1 else b z.1
  have inj : Function.Injective f := by
    rintro ⟨i,c⟩ ⟨j,d⟩ he
    change (if c=0 then a i else b i)=(if d=0 then a j else b j) at he
    by_cases hc : c = 0 <;> by_cases hd : d = 0
    · exact Prod.ext (ha.injective (by simpa only [ite_eq_left hc,ite_eq_left hd] using he)) (hc.trans hd.symm)
    · exact False.elim ((cross i j).ne (by simpa only [ite_eq_left hc,ite_eq_right hd] using he))
    · exact False.elim ((cross j i).ne (by simpa only [ite_eq_right hc,ite_eq_left hd] using he.symm))
    · have hcd : c=d := (Fin.eq_one_of_ne_zero c hc).trans (Fin.eq_one_of_ne_zero d hd).symm
      exact Prod.ext (hb.injective (by simpa only [ite_eq_right hc,ite_eq_right hd] using he)) hcd
  let p : ℕ × Fin 2 ↪ ι := ⟨f,inj⟩
  have p0 i : p (i,0) = a i := by simp [p,f]
  have p1 i : p (i,1) = b i := by simp [p,f]
  refine ⟨p,by simpa only [p0] using ha,by simpa only [p1] using hb,?_,?_,?_,?_⟩
  · intro j; rw [p0]; exact lower ((alu j).le.trans (P.min'_le l (mem_insert_self ..))) hL.choose_spec
  · intro j; rw [p1]; exact upper ((P.le_max' r (mem_insert_of_mem (mem_insert_self ..))).trans (bvl j).le) hR.choose_spec
  · intro i j; rw [p0,p1]; exact cross i j
  · intro i c H
    have H' : p (i,c) ∈ P := mem_insert_of_mem (mem_insert_of_mem H)
    by_cases hc : c = 0
    · subst c; rw [p0] at H'; exact (alu i).not_ge (P.min'_le _ H')
    · have h1 : c = 1 := Fin.eq_one_of_ne_zero c hc
      rw [h1,p1] at H'; exact (bvl i).not_ge (P.le_max' _ H')

namespace CutRows
variable {L R : Set ι} {E : Finset ι}

lemma inSides (C : CutRows ι L R E) (T : Set ℕ) : rowDomain C.pos T ⊆ L ∪ R := by
  rintro _ ⟨i,_,c,rfl⟩; by_cases h : c = 0
  · rw [h]; exact Or.inl (C.allLeft i)
  · have e : c = 1 := Fin.eq_one_of_ne_zero c h
    rw [e]; exact Or.inr (C.allRight i)

lemma left_infinite (C : CutRows ι L R E) {T : Set ℕ} (ht : T.Infinite) :
    (rowDomain C.pos T ∩ L).Infinite := by
  apply (ht.image C.down.injective.injOn).mono
  rintro _ ⟨i,hi,rfl⟩; exact ⟨⟨i,hi,0,rfl⟩,C.allLeft i⟩

lemma right_infinite (C : CutRows ι L R E) {T : Set ℕ} (ht : T.Infinite) (ds : Disjoint L R) :
    (rowDomain C.pos T \ L).Infinite := by
  apply (ht.image C.up.injective.injOn).mono
  rintro _ ⟨i,hi,rfl⟩; exact ⟨⟨i,hi,1,rfl⟩,fun h => (Set.disjoint_left.mp ds) h (C.allRight i)⟩

lemma endless (C : CutRows ι L R E) {T : Set ℕ} (ht : T.Infinite) : Endless (rowDomain C.pos T) := by
  obtain ⟨t,htt⟩ := ht.nonempty
  refine ⟨⟨_,t,htt,0,rfl⟩,?_⟩
  rintro _ ⟨i,hi,c,rfl⟩
  obtain ⟨j,hj,hij⟩ := ht.exists_gt i
  refine ⟨⟨C.pos (j,0),⟨j,hj,0,rfl⟩,?_⟩,⟨C.pos (j,1),⟨j,hj,1,rfl⟩,?_⟩⟩
  · by_cases hc : c = 0
    · subst c; exact C.down hij
    · have e : c = 1 := Fin.eq_one_of_ne_zero c hc
      rw [e]; exact C.separated _ _
  · by_cases hc : c = 0
    · subst c; exact C.separated _ _
    · have e : c = 1 := Fin.eq_one_of_ne_zero c hc
      rw [e]; exact C.up hij

#print axioms endless
end CutRows
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:35:16Z
284a58f3273a6f65b0652cb60a8fb55c14db8685b4bdc10942d4b8a4768ef86f  KiwiLean/R418/ContactReservoir.lean
'KiwiLean.R418.CutRows.endless' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:35:19Z
284a58f3273a6f65b0652cb60a8fb55c14db8685b4bdc10942d4b8a4768ef86f  KiwiLean/R418/ContactReservoir.lean
e605bd0d34327a0ac016ff807eac4f5fd9efc6a5550729f98866914d3eee6495  .lake/build/lib/lean/KiwiLean/R418/ContactReservoir.olean
```

## `KiwiLean/R418/ContactCriterion.lean`

```lean
import KiwiLean.R418.ContactReservoir
import KiwiLean.R418.PersistentProfile

/-! R418 Lemma 2 from the orbit formulations of BL's singleton cut,
endless-indiscernible triviality, and dp-minimality. No directional-contact
alternative is supplied as a hypothesis. -/
namespace KiwiLean.R418

open Finset
variable {ι κ α : Type*} [LinearOrder ι] [LinearOrder κ] {G : Subgroup (Equiv.Perm α)}

private theorem cut_exterior [NoMinOrder ι] [NoMaxOrder ι] {I : ι → α} (x : α)
    (out : x ∉ PersistentPatch G I) (C : SplitProfile G I x) :
    OrbitIndiscernibleOn G I (C.L ∪ C.R) {x} := by
  classical
  change ¬∀ E : Finset ι, ¬ OrbitIndiscernibleOn G I (↑E : Set ι)ᶜ {x} at out
  push Not at out
  obtain ⟨E,hE⟩ := out
  by_cases left : C.L.Nonempty
  · by_cases right : C.R.Nonempty
    · obtain ⟨l,hl⟩ := left; obtain ⟨r,hr⟩ := right
      apply restore_cut_sequence I x (C.L ∪ C.R) C.L _ _ C.same E (hE.mono (fun _ hw => hw.2))
      · exact (Set.Iio_infinite l).mono (fun a ha => by have H := C.lower (le_of_lt ha) hl; exact ⟨Or.inl H,H⟩)
      · exact (Set.Ioi_infinite r).mono (fun a ha => by
          have H := C.upper (le_of_lt ha) hr; exact ⟨Or.inr H,fun HH => (Set.disjoint_left.mp C.separated) HH H⟩)
    · intro n p q hp hq; apply C.same _ _ _ hp hq
      have H (f : Fin n ↪o ι) (hf : ∀ t, f t ∈ C.L ∪ C.R) : leftCount C.L f = n := by
        have sub (a : ι) (ha : a ∈ indexBlock f) : a ∈ C.L := by
          obtain ⟨j,_,rfl⟩ := mem_map.mp ha; exact (hf j).resolve_right (fun HH => right ⟨_,HH⟩)
        rw [leftCount,filter_true_of_mem sub,indexBlock_card]
      rw [H p hp,H q hq]
  · intro n p q hp hq; apply C.same _ _ _ hp hq
    have H := Set.not_nonempty_iff_eq_empty.mp left; simp [leftCount,H]

private theorem one_exception [NoMinOrder ι] [NoMaxOrder ι] {I : ι → α}
    (cuts : OneCutProfiles G I) {x : α} (out : x ∉ PersistentPatch G I) :
    ∃ e : Option ι, OrbitIndiscernibleOn G I {j | some j ≠ e} {x} := by
  obtain ⟨C,e,he⟩ := cuts x
  exact ⟨e,(cut_exterior x out C).mono (fun j hj => he j hj)⟩

private theorem broken_rows {I : ι → α} (y : α) (C : SplitProfile G I y) (hy : y ∈ PersistentPatch G I)
    {E : Finset ι} (rows : CutRows ι C.L C.R E) {T : Set ℕ} (ht : T.Infinite) :
    ¬OrbitIndiscernibleOn G I (rowDomain rows.pos T) {y} := by
  have sub := rows.inSides T
  have hl := rows.left_infinite ht
  have hr := rows.right_infinite ht C.separated
  obtain ⟨n,r,test⟩ := adjacent_cut_witness I y (C.L ∪ C.R) C.L
    (hl.mono (fun _ hw => ⟨sub hw.1,hw.2⟩)) (hr.mono (fun _ hw => ⟨sub hw.1,hw.2⟩)) C.same (C.sides hy).2.2
  exact cut_break_on_thinning I y (C.L ∪ C.R) C.L (rowDomain rows.pos T) sub hl hr r test

/-- The contact alternative of §5, derived without infinite Ramsey and
with literal persistent patches of the actual singleton sequences. -/
theorem persistent_contact [NoMinOrder ι] [NoMaxOrder ι] [NoMinOrder κ] [NoMaxOrder κ]
    (I : ι ↪ α) (J : κ ↪ α) (cutI : OneCutProfiles G I) (cutJ : OneCutProfiles G J)
    (trivI : EndlessTrivial G I) (trivJ : EndlessTrivial G J) (dp : NoDoubleBreak G I J)
    (meet : (PersistentPatch G I ∩ PersistentPatch G J).Nonempty) :
    (I ⁻¹' PersistentPatch G J).Infinite ∨ (J ⁻¹' PersistentPatch G I).Infinite := by
  classical
  by_cases fI : (I ⁻¹' PersistentPatch G J).Finite
  · by_cases fJ : (J ⁻¹' PersistentPatch G I).Finite
    · exfalso
      obtain ⟨y,hI,hJ⟩ := meet
      obtain ⟨CI,_,_⟩ := cutI y; obtain ⟨CJ,_,_⟩ := cutJ y
      let a := cutRows CI.L CI.R CI.lower CI.upper (CI.sides hI).1 (CI.sides hI).2.1 fI.toFinset
      let b := cutRows CJ.L CJ.R CJ.lower CJ.upper (CJ.sides hJ).1 (CJ.sides hJ).2.1 fJ.toFinset
      have aout (z : ℕ × Fin 2) : I (a.pos z) ∉ PersistentPatch G J :=
        fun H => a.avoid z.1 z.2 (fI.mem_toFinset.mpr H)
      have bout (z : ℕ × Fin 2) : J (b.pos z) ∉ PersistentPatch G I :=
        fun H => b.avoid z.1 z.2 (fJ.mem_toFinset.mpr H)
      choose A hA using fun z => one_exception cutJ (aout z)
      choose B hB using fun z => one_exception cutI (bout z)
      obtain ⟨T,S,hT,hS,_,free⟩ := mutually_exception_free_rows a.pos b.pos A B
      let TI := rowDomain a.pos T
      let SJ := rowDomain b.pos S
      have mutI : IndiscOverSet G I TI (J '' SJ) := by
        intro D hd; apply trivI TI (a.endless hT) D
        intro x hx
        obtain ⟨j,⟨r,hr,c,hc⟩,hj⟩ := hd hx
        subst j; subst x
        apply (hB (r,c)).mono
        rintro _ ⟨i,hi,d,rfl⟩; exact ((free i hi r hr d c).2).symm
      have mutJ : IndiscOverSet G J SJ (I '' TI) := by
        intro D hd; apply trivJ SJ (b.endless hS) D
        intro x hx
        obtain ⟨i,⟨r,hr,c,hc⟩,hi⟩ := hd hx
        subst i; subst x
        apply (hA (r,c)).mono
        rintro _ ⟨j,hj,d,rfl⟩; exact ((free r hr j hj c d).1).symm
      rcases dp TI SJ (a.endless hT) (b.endless hS) mutI mutJ y with fail | fail
      · exact broken_rows y CI hI a hT fail
      · exact broken_rows y CJ hJ b hS fail
    · exact Or.inr fJ
  · exact Or.inl fI

#print axioms persistent_contact
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:35:26Z
0225b0ffcf46072aff7ce4a2f1d11e56d9eb8573d30c98b08376a70771157053  KiwiLean/R418/ContactCriterion.lean
'KiwiLean.R418.persistent_contact' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:35:28Z
0225b0ffcf46072aff7ce4a2f1d11e56d9eb8573d30c98b08376a70771157053  KiwiLean/R418/ContactCriterion.lean
26bf12047b36379a9c16ae96501266db8b59662854a0be990208b5ec57397a20  .lake/build/lib/lean/KiwiLean/R418/ContactCriterion.olean
```

## `KiwiLean/R418/CanonicalCategoricity.lean`

```lean
import KiwiLean.R418.CanonicalFiniteTypes
import KiwiLean.R418.CanonicalAutomorphisms
import Mathlib.ModelTheory.PartialEquiv

/-! Oligomorphy of a true action gives ω-categoricity of its actual canonical theory. The
back-and-forth takes place between arbitrary countable models, not just between copies of an
already chosen model. This supplies the remaining ambient standard hypotheses for application
of the independent Bodor classification; it does not assert that classification. -/
namespace KiwiLean.R418
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open scoped FirstOrder Cardinal
variable {α M N : Type*} (G : Subgroup (_root_.Equiv.Perm α)) [Infinite α]
local instance action_relational : (actionLanguage G).IsRelational := fun _=>inferInstanceAs (IsEmpty Empty)

/-- A tuple recording a finite substructure, and any tuple of the same complete type,
canonically determine a strong embedding of that substructure into the second model.
The tuple may repeat. -/
private theorem embedding_of_enumeration {L : Language} [L.IsRelational] [L.Structure M] [L.Structure N]
    {τ : Type*} (S : L.Substructure M) (x : τ→S) (y : τ→N) (onto : Function.Surjective x)
    (eq : ∀φ:L.Formula τ, φ.Realize (Subtype.val ∘x) ↔ φ.Realize y) :
    ∃f:S↪[L]N,∀i,f (x i)=y i := by
  classical
  choose pre inv using onto
  let g (s : S) := y (pre s)
  have ident (i j : τ) : (x i=x j) ↔ y i=y j := by
    have H := eq ((Term.var i).equal (Term.var j))
    rw [Formula.realize_equal,Formula.realize_equal] at H
    exact Subtype.ext_iff.trans H
  have atx (i : τ) : g (x i)=y i := (ident _ _).mp (inv _)
  refine ⟨{ toFun := g
            inj' := fun a b h=>(inv a).symm.trans (((ident _ _).mpr h).trans (inv b))
            map_fun' := fun {n} f=>isEmptyElim f
            map_rel' := ?_ },atx⟩
  intro n R u
  have H := eq (R.formula (fun i=>Term.var (pre (u i))))
  rw [Formula.realize_rel,Formula.realize_rel] at H
  change Structure.RelMap R (fun j=>(x (pre (u j))).val) ↔ Structure.RelMap R (g∘u) at H
  change Structure.RelMap R (g∘u) ↔ Structure.RelMap R (fun j=>(u j).val)
  simpa only [inv] using H.symm

variable [ (actionLanguage G).Structure M] [(actionLanguage G).Structure N]
variable [M ⊨ (actionLanguage G).completeTheory α] [N ⊨ (actionLanguage G).completeTheory α]

omit [Infinite α] [M ⊨ (actionLanguage G).completeTheory α] [N ⊨ (actionLanguage G).completeTheory α] in
private theorem orbit_atom_transfer_across_embedding (τ : Type*) [Fintype τ]
    (a : τ→α) (S : (actionLanguage G).Substructure M) (u : τ→S) (f : S↪[actionLanguage G]N) :
    (orbitAtom G a).Realize (f∘u) ↔ (orbitAtom G a).Realize (Subtype.val ∘u) := by
  let e := (Fintype.equivFin τ).symm
  simp only [orbitAtom,Formula.realize_rel,Term.realize_var]
  exact f.map_rel' _ (u∘e)

private theorem enumeration_elementary (oligo : ∀n,Finite (TupleOrbits G α n))
    (τ : Type*) [Fintype τ] (S : (actionLanguage G).Substructure M) (u : τ→S) (f : S↪[actionLanguage G]N) :
    ∀φ:(actionLanguage G).Formula τ,φ.Realize (Subtype.val∘u) ↔ φ.Realize (f∘u) := by
  obtain ⟨o,atO⟩ := canonical_model_tuple_type G oligo τ M (Subtype.val∘u)
  have base := (realize_orbitAtom G o.out o.out).mpr (MatchOrbit.refl ..)
  have H := (orbit_atom_transfer_across_embedding G τ o.out S u f).mpr ((atO _).mpr base)
  exact fun φ=>(atO φ).trans (canonical_orbit_atom_isolates G τ N o (f∘u) H φ).symm

/-- Each finite partial isomorphism extends over one more element of its source.
A single existential over the isolated orbit atom suffices; no saturation is assumed. -/
theorem canonical_extension_pair (oligo : ∀n,Finite (TupleOrbits G α n)) : (actionLanguage G).IsExtensionPair M N := by
  classical
  let L := actionLanguage G
  apply isExtensionPair_iff_exists_embedding_closure_singleton_sup.mpr
  intro S sFG f m
  let : Finite S := sFG.finite
  let : Fintype S := Fintype.ofFinite _
  let W : L.Substructure M := Substructure.closure L {m} ⊔ S
  let u : S⊕Unit→M := Sum.elim Subtype.val (fun _=>m)
  obtain ⟨o,same⟩ := canonical_model_tuple_type G oligo (S⊕Unit) M u
  let atom := orbitAtom G o.out
  let ψ := atom.iExs Unit
  have atomM : atom.Realize u := (same _).mpr ((realize_orbitAtom G _ _).mpr (MatchOrbit.refl ..))
  have existsM : ψ.Realize (Subtype.val:S→M) := Formula.realize_iExs.mpr ⟨fun _=>m,atomM⟩
  have existsN : ψ.Realize (f:S→N) := (enumeration_elementary G oligo S S id f ψ).mp existsM
  obtain ⟨r,rr⟩ := Formula.realize_iExs.mp existsN
  let y : S⊕Unit→N := Sum.elim f r
  have eqT (φ : L.Formula (S⊕Unit)) := (same φ).trans (canonical_orbit_atom_isolates G (S⊕Unit) N o y rr φ).symm
  let w (a : S⊕Unit) : W := ⟨u a,by cases a with
                                      | inl s=>exact (show S≤W from le_sup_right) s.property
                                      | inr _=>exact (show Substructure.closure L {m}≤W from le_sup_left) (Substructure.subset_closure (Set.mem_singleton m))⟩
  have on : Function.Surjective w := by
    intro z
    have eqw : (W:Set M)=insert m (S:Set M) := by
      calc (W:Set M) = (Substructure.closure L (insert m (S:Set M)):Set M) := by rw [Substructure.closure_insert,Substructure.closure_eq]
           _ = _ := Substructure.closure_eq_of_isRelational _ _
    have hz : z.val∈insert m (S:Set M) := eqw ▸ z.property
    rcases hz with h|h
    · exact ⟨.inr (),Subtype.ext h.symm⟩
    · exact ⟨.inl ⟨z.val,h⟩,rfl⟩
  obtain ⟨g,good⟩ := embedding_of_enumeration W w y on eqT
  refine ⟨g,Embedding.ext (fun s=>(good (.inl s)).symm)⟩

/-- Every pair of countably infinite canonical-theory models is actually isomorphic. -/
theorem canonical_countable_categoricity (oligo : ∀n,Finite (TupleOrbits G α n)) :
    (Cardinal.aleph0).Categorical ((actionLanguage G).completeTheory α) := by
  classical
  intro D E dcount ecount
  obtain ⟨_⟩ := Cardinal.denumerable_iff.mpr dcount
  obtain ⟨_⟩ := Cardinal.denumerable_iff.mpr ecount
  let L := actionLanguage G
  let S : L.Substructure D := Substructure.closure L ∅
  let : IsEmpty S := ⟨fun x=> ((Substructure.mem_closure_iff_of_isRelational L ∅ x.val).mp x.property).elim⟩
  let x : Empty→S := Empty.elim
  let y : Empty→E := Empty.elim
  have on : Function.Surjective x := fun z=>isEmptyElim z
  have eqT (φ : L.Formula Empty) : φ.Realize (Subtype.val∘x) ↔ φ.Realize y := by
    have h := (realize_iff_of_model_completeTheory α D φ).trans (realize_iff_of_model_completeTheory α E φ).symm
    change φ.Realize (Subtype.val∘x) ↔ φ.Realize y
    rw [show (Subtype.val∘x)=(default : Empty→D) from Subsingleton.elim _ _,
        show y=(default : Empty→E) from Subsingleton.elim _ _]
    exact h
  obtain ⟨f,_⟩ := embedding_of_enumeration S x y on eqT
  let seed : L.FGEquiv D E := ⟨⟨S,_,f.equivRange⟩,Substructure.fg_iff_finite.mpr inferInstance⟩
  obtain ⟨e,_⟩ := equiv_between_cg cg_of_countable cg_of_countable seed (canonical_extension_pair G oligo) (canonical_extension_pair G oligo)
  exact ⟨e⟩

#print axioms canonical_extension_pair
#print axioms canonical_countable_categoricity
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:34:29Z
98abc4c24041dc2214070b4a4335d3b0f2f8098f65ad57089d33b28bdf4b517f  KiwiLean/R418/CanonicalCategoricity.lean
'KiwiLean.R418.canonical_extension_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.canonical_countable_categoricity' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:34:32Z
98abc4c24041dc2214070b4a4335d3b0f2f8098f65ad57089d33b28bdf4b517f  KiwiLean/R418/CanonicalCategoricity.lean
1d6507b3f2cd108ae622cb56349b78326e732eb4b2a6e5407171a02ccbbad0d7  .lake/build/lib/lean/KiwiLean/R418/CanonicalCategoricity.olean
```

## `KiwiLean/R418/ModelPatternTransfer.lean`

```lean
import KiwiLean.R418.CanonicalFiniteTypes
import KiwiLean.R418.ComponentHalfGraphs

/-! Model-theoretic coding and order witnesses may originally be provided in a large
model of the complete theory. Each *entire finite array* transfers simultaneously to the
original permutation domain, including repeated parameters, selectors, and cell entries.
There is no assertion that a large model must have been supplied with such a pattern. -/
namespace KiwiLean.R418
open FirstOrder FirstOrder.Language
open scoped FirstOrder
variable {α : Type*} [Infinite α] (G : Subgroup (_root_.Equiv.Perm α))

private theorem tuple_transfer_relabel (oligo : ∀n,Finite (TupleOrbits G α n))
    {τ : Type*} [Fintype τ] (N : Type*) [(actionLanguage G).Structure N]
    [N ⊨ (actionLanguage G).completeTheory α] (u : τ→N) :
    ∃v : τ→α, ∀ {σ : Type} (φ : (actionLanguage G).Formula σ) (f : σ→τ),
      φ.Realize (u∘f) ↔ φ.Realize (v∘f) := by
  obtain ⟨o,h⟩ := canonical_model_tuple_type G oligo τ N u
  exact ⟨o.out,fun φ f=>Formula.realize_relabel.symm.trans ((h (φ.relabel f)).trans Formula.realize_relabel)⟩

/-- Genuine finite halfgraphs transfer from arbitrary models and parameter tuples.
Different arities can come from different models. -/
theorem singleton_cut_pattern_in_original (oligo : ∀n,Finite (TupleOrbits G α n))
    (N : Type*) [(actionLanguage G).Structure N] [N ⊨ (actionLanguage G).completeTheory α]
    {k n : ℕ} (ψ : (actionLanguage G).Formula (Fin 0 ⊕ Fin k ⊕ Fin 1))
    (obj : Fin n→N) (cut : Fin n→Fin k→N)
    (eval : ∀ i j, ψ.Realize (Sum.elim Fin.elim0 (Sum.elim (cut i) (fun _=>obj j))) ↔ j < i) :
    ∃ (s : Fin n→α) (marks : Fin n→Fin k→α), ∀ i j,
      ψ.Realize (Sum.elim Fin.elim0 (Sum.elim (marks i) (fun _=>s j))) ↔ j < i := by
  let X := Fin n ⊕ (Fin n×Fin k)
  let u : X→N := Sum.elim obj (Function.uncurry cut)
  obtain ⟨v,h⟩ := tuple_transfer_relabel G oligo N u
  refine ⟨v ∘ Sum.inl,fun i j=>v (.inr (i,j)),?_⟩
  intro i j
  let f : Fin 0 ⊕ Fin k ⊕ Fin 1 → X := Sum.elim Fin.elim0 (Sum.elim (fun t=>.inr (i,t)) (fun _=>.inl j))
  have su : u∘f=Sum.elim Fin.elim0 (Sum.elim (cut i) (fun _=>obj j)) := by
    funext a; rcases a with t|t|t; exact Fin.elim0 t; rfl; rfl
  have sv : v∘f=Sum.elim Fin.elim0 (Sum.elim (fun t=>v (.inr (i,t))) (fun _=>v (.inl j))) := by
    funext a; rcases a with t|t|t; exact Fin.elim0 t; rfl; rfl
  have hz := h ψ f; rw [su,sv] at hz; exact hz.symm.trans (eval i j)

/-- One complete finite coding grid transfers as a unit: it is not sufficient to
choose unrelated realisations of its true cells. The false cells transfer as well. -/
theorem formula_grid_in_original (oligo : ∀n,Finite (TupleOrbits G α n))
    (N : Type*) [(actionLanguage G).Structure N] [N ⊨ (actionLanguage G).completeTheory α]
    {p a b m : ℕ} (ψ : (actionLanguage G).Formula (GridVariables p a b))
    (params : Fin p→N) (left : Fin m→Fin a→N) (right : Fin m→Fin b→N) (cell : Fin m×Fin m→N)
    (detect : ∀i j z, ψ.Realize (gridTuple params (left i) (right j) (cell z)) ↔ z=(i,j)) :
    Nonempty (FormulaGrid G ψ m) := by
  let X := Fin p ⊕ ((Fin m×Fin a) ⊕ ((Fin m×Fin b) ⊕ (Fin m×Fin m)))
  let u : X→N := Sum.elim params (Sum.elim (Function.uncurry left) (Sum.elim (Function.uncurry right) cell))
  obtain ⟨v,h⟩ := tuple_transfer_relabel G oligo N u
  let cp := v ∘ Sum.inl
  let cl (i : Fin m) (t : Fin a) := v (.inr (.inl (i,t)))
  let cr (j : Fin m) (t : Fin b) := v (.inr (.inr (.inl (j,t))))
  let cc (z : Fin m×Fin m) := v (.inr (.inr (.inr z)))
  refine ⟨⟨cp,cl,cr,cc,?_⟩⟩
  intro i j z
  let f : GridVariables p a b→X := gridTuple Sum.inl (fun t=>.inr (.inl (i,t)))
    (fun t=>.inr (.inr (.inl (j,t)))) (.inr (.inr (.inr z)))
  have su : u∘f=gridTuple params (left i) (right j) (cell z) := by funext t; rcases t with t|t|t|t <;> rfl
  have sv : v∘f=gridTuple cp (cl i) (cr j) (cc z) := by funext t; rcases t with t|t|t|t <;> rfl
  have hz := h ψ f; rw [su,sv] at hz; exact hz.symm.trans (detect i j z)

#print axioms singleton_cut_pattern_in_original
#print axioms formula_grid_in_original
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:35:51Z
c4f181cd32e63f48ef50071b09cc1805d47616ffdcb3086374dddb1f48ff3e0a  KiwiLean/R418/ModelPatternTransfer.lean
'KiwiLean.R418.singleton_cut_pattern_in_original' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.formula_grid_in_original' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:35:55Z
c4f181cd32e63f48ef50071b09cc1805d47616ffdcb3086374dddb1f48ff3e0a  KiwiLean/R418/ModelPatternTransfer.lean
2d15e70d745126bee0758025d8d1d94a61c33b7e72b7edc97f3c30d3c81c5aef  .lake/build/lib/lean/KiwiLean/R418/ModelPatternTransfer.olean
```

## `KiwiLean/R418/CellularBothRates.lean`

```lean
import KiwiLean.R418.CellularLabelled
import KiwiLean.R418.CellularSetRate

/-! Unconditional both-rate exact subclass of Cameron: on an original infinite hereditary
cellular action, both limits *and their precise values* follow without invoking the classification
of oligomorphic groups or any hypotheses about the unknown limits. Independent of anchored patches. -/
namespace KiwiLean.R418
open Filter
open scoped NNReal ENNReal Topology
variable {α : Type*}

/-- No oligomorphy hypotheses supplied in addition to the concrete structural construction:
both full actual profiles are finite in each degree and converge at the sharp roots 0 and 1. -/
theorem cameron_limits_on_cellular [Infinite α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)} (C : CellularGenerated G) :
    (∀n,Finite (TupleOrbits G α n) ∧ Finite (SetOrbits G α n)) ∧
    Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 0) ∧ Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 1) :=
  ⟨fun n=>⟨(cellular_labelled_entire C).1 n,DecorationGraph.cellular_finite_set_orbits C n⟩,
   cellular_tuple_root_limit C,DecorationGraph.cellular_set_root_limit C⟩

#print axioms cameron_limits_on_cellular
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:35:40Z
16b2d61c335975e5eb97813daf96ad109664d0d3d91bd408b8a1163855bb6bec  KiwiLean/R418/CellularBothRates.lean
'KiwiLean.R418.cameron_limits_on_cellular' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:35:43Z
16b2d61c335975e5eb97813daf96ad109664d0d3d91bd408b8a1163855bb6bec  KiwiLean/R418/CellularBothRates.lean
19acd9c8759119fa593d99661cd5f5a72f8c150663e8fca5855f8db4be37c59e  .lake/build/lib/lean/KiwiLean/R418/CellularBothRates.olean
```

## Manifest

```json
[
  {
    "path": "KiwiLean/R418/PersistentProfile.lean",
    "source_sha256": "867ae176d2e64ee52d73517ae1f8e6fb286432589bcdc9953ca178e92250a414",
    "olean_sha256": "57d7a2bf9ab33bc8f53c085f0618fc6c88097dfbe73849fb44a39f3b7adbfad6",
    "axioms": {
      "KiwiLean.R418.SplitProfile.sides": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/ContactRows.lean",
    "source_sha256": "0aabcec4019abc1eb59258b5c2130e122b87fc2799993b84f722bb729e675742",
    "olean_sha256": "bb91171b2c709865d06405f1b081b13539cb074dcd8f63fd7e53f717ef90ee47",
    "axioms": {
      "KiwiLean.R418.mutually_exception_free_rows": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.cut_break_on_thinning": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/ContactReservoir.lean",
    "source_sha256": "284a58f3273a6f65b0652cb60a8fb55c14db8685b4bdc10942d4b8a4768ef86f",
    "olean_sha256": "e605bd0d34327a0ac016ff807eac4f5fd9efc6a5550729f98866914d3eee6495",
    "axioms": {
      "KiwiLean.R418.CutRows.endless": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/ContactCriterion.lean",
    "source_sha256": "0225b0ffcf46072aff7ce4a2f1d11e56d9eb8573d30c98b08376a70771157053",
    "olean_sha256": "26bf12047b36379a9c16ae96501266db8b59662854a0be990208b5ec57397a20",
    "axioms": {
      "KiwiLean.R418.persistent_contact": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/CanonicalCategoricity.lean",
    "source_sha256": "98abc4c24041dc2214070b4a4335d3b0f2f8098f65ad57089d33b28bdf4b517f",
    "olean_sha256": "1d6507b3f2cd108ae622cb56349b78326e732eb4b2a6e5407171a02ccbbad0d7",
    "axioms": {
      "KiwiLean.R418.canonical_extension_pair": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.canonical_countable_categoricity": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/ModelPatternTransfer.lean",
    "source_sha256": "c4f181cd32e63f48ef50071b09cc1805d47616ffdcb3086374dddb1f48ff3e0a",
    "olean_sha256": "2d15e70d745126bee0758025d8d1d94a61c33b7e72b7edc97f3c30d3c81c5aef",
    "axioms": {
      "KiwiLean.R418.singleton_cut_pattern_in_original": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.formula_grid_in_original": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/CellularBothRates.lean",
    "source_sha256": "16b2d61c335975e5eb97813daf96ad109664d0d3d91bd408b8a1163855bb6bec",
    "olean_sha256": "19acd9c8759119fa593d99661cd5f5a72f8c150663e8fca5855f8db4be37c59e",
    "axioms": {
      "KiwiLean.R418.cameron_limits_on_cellular": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  }
]
```

