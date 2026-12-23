# R418: intrinsic anchored shuffle and finite-contact compression

Verified the manuscript’s main quantitative Lemma 1 from the rationalizable row criteria using actual original group moves: a single common fixed pad width, independent placements, full finite shuffle, and the exact marker entropy. Both normalized-tuple and genuine unlabelled-set orbit estimates over finite exteriors follow. Persistent contact (Lemma 2) is proved, and these give true numerical palettes and compression from the singleton criteria already independently derived from finite lower labelled growth. This checkpoint does not invoke or prove the external closed-group cellular classification or the arbitrary Cameron endpoints.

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
      "module": "PersistentProfile",
      "source_sha256": "867ae176d2e64ee52d73517ae1f8e6fb286432589bcdc9953ca178e92250a414",
      "object_sha256": "57d7a2bf9ab33bc8f53c085f0618fc6c88097dfbe73849fb44a39f3b7adbfad6",
      "strict_log": "START=2026-12-23T02:33:34Z\n867ae176d2e64ee52d73517ae1f8e6fb286432589bcdc9953ca178e92250a414  KiwiLean/R418/PersistentProfile.lean\n'KiwiLean.R418.SplitProfile.sides' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:33:36Z\n867ae176d2e64ee52d73517ae1f8e6fb286432589bcdc9953ca178e92250a414  KiwiLean/R418/PersistentProfile.lean\n57d7a2bf9ab33bc8f53c085f0618fc6c88097dfbe73849fb44a39f3b7adbfad6  .lake/build/lib/lean/KiwiLean/R418/PersistentProfile.olean\n"
    },
    {
      "module": "ContactRows",
      "source_sha256": "0aabcec4019abc1eb59258b5c2130e122b87fc2799993b84f722bb729e675742",
      "object_sha256": "bb91171b2c709865d06405f1b081b13539cb074dcd8f63fd7e53f717ef90ee47",
      "strict_log": "START=2026-12-23T02:33:43Z\n0aabcec4019abc1eb59258b5c2130e122b87fc2799993b84f722bb729e675742  KiwiLean/R418/ContactRows.lean\n'KiwiLean.R418.mutually_exception_free_rows' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.cut_break_on_thinning' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:33:45Z\n0aabcec4019abc1eb59258b5c2130e122b87fc2799993b84f722bb729e675742  KiwiLean/R418/ContactRows.lean\nbb91171b2c709865d06405f1b081b13539cb074dcd8f63fd7e53f717ef90ee47  .lake/build/lib/lean/KiwiLean/R418/ContactRows.olean\n"
    },
    {
      "module": "ContactReservoir",
      "source_sha256": "284a58f3273a6f65b0652cb60a8fb55c14db8685b4bdc10942d4b8a4768ef86f",
      "object_sha256": "e605bd0d34327a0ac016ff807eac4f5fd9efc6a5550729f98866914d3eee6495",
      "strict_log": "START=2026-12-23T02:35:16Z\n284a58f3273a6f65b0652cb60a8fb55c14db8685b4bdc10942d4b8a4768ef86f  KiwiLean/R418/ContactReservoir.lean\n'KiwiLean.R418.CutRows.endless' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:35:19Z\n284a58f3273a6f65b0652cb60a8fb55c14db8685b4bdc10942d4b8a4768ef86f  KiwiLean/R418/ContactReservoir.lean\ne605bd0d34327a0ac016ff807eac4f5fd9efc6a5550729f98866914d3eee6495  .lake/build/lib/lean/KiwiLean/R418/ContactReservoir.olean\n"
    },
    {
      "module": "ContactCriterion",
      "source_sha256": "0225b0ffcf46072aff7ce4a2f1d11e56d9eb8573d30c98b08376a70771157053",
      "object_sha256": "26bf12047b36379a9c16ae96501266db8b59662854a0be990208b5ec57397a20",
      "strict_log": "START=2026-12-23T02:35:26Z\n0225b0ffcf46072aff7ce4a2f1d11e56d9eb8573d30c98b08376a70771157053  KiwiLean/R418/ContactCriterion.lean\n'KiwiLean.R418.persistent_contact' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:35:28Z\n0225b0ffcf46072aff7ce4a2f1d11e56d9eb8573d30c98b08376a70771157053  KiwiLean/R418/ContactCriterion.lean\n26bf12047b36379a9c16ae96501266db8b59662854a0be990208b5ec57397a20  .lake/build/lib/lean/KiwiLean/R418/ContactCriterion.olean\n"
    },
    {
      "module": "BankFrame",
      "source_sha256": "0c75fc184b2a1c2d57b4960af588d870ef80b8a493393c6c6c8c23e539e03409",
      "object_sha256": "e1ab7a79b5b1a1e4fac1b5e368166234588962e3fac04a963f50b47fa785a124",
      "strict_log": "START=2026-12-23T02:35:28Z\n0c75fc184b2a1c2d57b4960af588d870ef80b8a493393c6c6c8c23e539e03409  KiwiLean/R418/BankFrame.lean\n'KiwiLean.R418.realized_bank_frame' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:35:31Z\n0c75fc184b2a1c2d57b4960af588d870ef80b8a493393c6c6c8c23e539e03409  KiwiLean/R418/BankFrame.lean\ne1ab7a79b5b1a1e4fac1b5e368166234588962e3fac04a963f50b47fa785a124  .lake/build/lib/lean/KiwiLean/R418/BankFrame.olean\n"
    },
    {
      "module": "PatchBankProof",
      "source_sha256": "19c1d1c843bf45a2dc4e2acb9f17ac21eac3bf38d8a406a22582f808733f3755",
      "object_sha256": "628def2f4497952f00f5bbe5816c824a1feaedfbed8d6b837e62ba9c8038680b",
      "strict_log": "START=2026-12-23T02:35:32Z\n19c1d1c843bf45a2dc4e2acb9f17ac21eac3bf38d8a406a22582f808733f3755  KiwiLean/R418/PatchBankProof.lean\n'KiwiLean.R418.construct_patch_transports' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:35:34Z\n19c1d1c843bf45a2dc4e2acb9f17ac21eac3bf38d8a406a22582f808733f3755  KiwiLean/R418/PatchBankProof.lean\n628def2f4497952f00f5bbe5816c824a1feaedfbed8d6b837e62ba9c8038680b  .lake/build/lib/lean/KiwiLean/R418/PatchBankProof.olean\n"
    },
    {
      "module": "QuantitativePatch",
      "source_sha256": "d80e0331040a5821420f87f202b06da6a7f7163039463647eab9744691ea1103",
      "object_sha256": "fdcd375185cfd70a7fe5c27987d420a086c65e01e3600004263471a6d87b508d",
      "strict_log": "START=2026-12-23T02:35:34Z\nd80e0331040a5821420f87f202b06da6a7f7163039463647eab9744691ea1103  KiwiLean/R418/QuantitativePatch.lean\n'KiwiLean.R418.tuple_patch_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.set_patch_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:35:37Z\nd80e0331040a5821420f87f202b06da6a7f7163039463647eab9744691ea1103  KiwiLean/R418/QuantitativePatch.lean\nfdcd375185cfd70a7fe5c27987d420a086c65e01e3600004263471a6d87b508d  .lake/build/lib/lean/KiwiLean/R418/QuantitativePatch.olean\n"
    },
    {
      "module": "QuantitativeComponent",
      "source_sha256": "236255377d68ce804b035dd9beaf1e07d567820e5c605bd4a960522555d73704",
      "object_sha256": "6eca0975c43187ed6821ae5543b39fb98c087fdb2e226b433362a64b9494f86d",
      "strict_log": "START=2026-12-23T02:35:50Z\n236255377d68ce804b035dd9beaf1e07d567820e5c605bd4a960522555d73704  KiwiLean/R418/QuantitativeComponent.lean\n'KiwiLean.R418.quantified_tuple_palette' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.quantified_set_palette' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.compresses_from_singleton_inputs' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:35:55Z\n236255377d68ce804b035dd9beaf1e07d567820e5c605bd4a960522555d73704  KiwiLean/R418/QuantitativeComponent.lean\n6eca0975c43187ed6821ae5543b39fb98c087fdb2e226b433362a64b9494f86d  .lake/build/lib/lean/KiwiLean/R418/QuantitativeComponent.olean\n"
    }
  ]
}
```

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

## `KiwiLean/R418/BankFrame.lean`

```lean
import KiwiLean.R418.LocalTransport
import KiwiLean.R418.BankOrder

/-! Concrete finite anchor frames in an arbitrary permutation subgroup.
The point and tuple/set collections may live in an infinite domain. -/
namespace KiwiLean.R418

open Finset
variable {ι α : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

private noncomputable def enumPoints (K : Finset α) {n : ℕ} (h : K.card = n) : Fin n ↪ α :=
  (Fintype.equivFinOfCardEq (α := ↑K) (by simpa only [Fintype.card_coe] using h)).symm.toEmbedding.trans
    (Function.Embedding.subtype _)

private lemma enum_mem (K : Finset α) {n : ℕ} (h : K.card = n) (j : Fin n) : enumPoints K h j ∈ K :=
  (Fintype.equivFinOfCardEq (α := ↑K) (by simpa only [Fintype.card_coe] using h)).symm j |>.property

private lemma enum_onto (K : Finset α) {n : ℕ} (h : K.card = n) {x : α} (hx : x ∈ K) :
    ∃ j, enumPoints K h j = x := by
  let e := Fintype.equivFinOfCardEq (α := ↑K) (by simpa only [Fintype.card_coe] using h)
  exact ⟨e ⟨x,hx⟩,congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)⟩

private def mkIndex (h k : ℕ) : Fin (k+1) ↪o Fin (bankSize h k) :=
  OrderEmbedding.ofStrictMono (bankMark h k) (fun i j Hij => by change h+i.val < h+j.val; omega)

private def srcEmb {h k : ℕ} (a b : Fin (bankSize h k) ↪o ι) (sep : ∀ i j, a i < b j)
    (i : Fin k) : Fin (k+1) ↪o ι := (mkIndex h k).trans (bankList a b sep (h+i.val+1))

private lemma src_apply {h k : ℕ} (a b : Fin (bankSize h k) ↪o ι) (sep : ∀ i j, a i < b j)
    (i : Fin k) (j : Fin (k+1)) : srcEmb a b sep i j = bankMarker a b i j := by
  change (if h+j.val < h+i.val+1 then _ else _) = (if j.val ≤ i.val then _ else _)
  by_cases H : j.val ≤ i.val
  · rw [ite_eq_left H,ite_eq_left (by omega)]; rfl
  · rw [ite_eq_right H,ite_eq_right (by omega)]; rfl

/-- Put the actual banks and the D-pointwise transports into a concrete
frame. Its permanent width is exactly |D|+2h; no dependence on k. -/
theorem realized_bank_frame (I : ι ↪ α) (D U : Finset α) (DJ J : Set ι)
    (indD : OrbitIndiscernibleOn G I DJ D) {h k n : ℕ} (hk : 0 < k) (u : Fin n)
    (ord : ∀ p q : Fin (n+1) ↪o ι, (∀ j, p j ∈ J) → (∀ j, q j ∈ J) →
      ¬MatchOrbit G ∅ (I ∘ p) ((I ∘ q) ∘ Equiv.swap u.castSucc u.succ))
    (hl : u.val ≤ h) (hr : n-(u.val+1) ≤ h) (a b : Fin (bankSize h k) ↪o ι)
    (sep : ∀ i j, a i < b j) (haD : ∀ j, a j ∈ DJ) (hbD : ∀ j, b j ∈ DJ)
    (haJ : ∀ j, a j ∈ J) (hbJ : ∀ j, b j ∈ J)
    (offa : ∀ j, I (a j) ∉ D ∧ I (a j) ∉ U) (offb : ∀ j, I (b j) ∉ D ∧ I (b j) ∉ U)
    (disDU : Disjoint D U)
    (cut : ∀ x ∈ U, ∀ i j : Fin k,
      (¬MarkerMatch G I x (bankPadSet a b) (bankMarker a b i j.castSucc) (bankMarker a b i j.succ)) ↔ j = i) :
    ∃ F : LocalTransports G α (D.card+(h+h)) k, F.D = D ∧
      (∀ x ∈ U, ∀ j, x ≠ F.pads j) ∧ (∀ x ∈ U, ∀ i j, x ≠ F.source i j) ∧
      ∀ x ∈ U, ∀ i j, CutChange G F.test (F.source i) j x ↔ j = i := by
  classical
  let A := univ.map ((leftPadEmb h k).trans a).toEmbedding
  let B := univ.map ((rightPadEmb h k).trans b).toEmbedding
  let P := bankPadSet a b
  let V := P.map I
  let K := D ∪ V
  have low {x : ι} (hx : x ∈ A) : ∃ t : Fin h, a (bankLeft h k t) = x := by
    obtain ⟨t,_,ht⟩ := mem_map.mp hx; exact ⟨t,ht⟩
  have high {x : ι} (hx : x ∈ B) : ∃ t : Fin h, b (bankRight h k t) = x := by
    obtain ⟨t,_,ht⟩ := mem_map.mp hx; exact ⟨t,ht⟩
  have ab : Disjoint A B := disjoint_left.mpr (fun x ha hb => by
    obtain ⟨t,ht⟩ := low ha; obtain ⟨s,hs⟩ := high hb
    exact (sep (bankLeft h k t) (bankRight h k s)).ne (ht.trans hs.symm))
  have hP : P.card = h+h := by change (A ∪ B).card = _; rw [card_union_of_disjoint ab]; simp [A,B]
  have hV : V.card = h+h := (card_map I).trans hP
  have padOff {x : ι} (hx : x ∈ P) : I x ∉ D ∧ I x ∉ U := by
    rcases mem_union.mp hx with HH | HH
    · obtain ⟨t,rfl⟩ := low HH; exact offa _
    · obtain ⟨t,rfl⟩ := high HH; exact offb _
  have dV : Disjoint D V := disjoint_left.mpr (fun x hd hv => by
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hv; exact (padOff hz).1 hd)
  have hK : K.card = D.card+(h+h) := (card_union_of_disjoint dV).trans (congrArg (D.card+·) hV)
  let test := enumPoints V hV
  let pads := enumPoints K hK
  let m := ((mkIndex h k).trans a).toEmbedding.trans I
  let Ms (i : Fin k) := (srcEmb a b sep i).toEmbedding.trans I
  have ma (j) : m j = I (a (bankMark h k j)) := rfl
  have sa i j : Ms i j = I (bankMarker a b i j) := congrArg I (src_apply a b sep i j)
  have getTest (x : ι) (hx : x ∈ P) : ∃ t, test t = I x := enum_onto V hV (mem_map_of_mem I hx)
  have testSource (t : Fin (h+h)) : ∃ z ∈ P, I z = test t := mem_map.mp (enum_mem V hV t)
  have avoidM (j) : I (a (bankMark h k j)) ∉ V := by
    intro H; obtain ⟨z,hz,he⟩ := mem_map.mp H
    have vv := I.injective he
    rcases mem_union.mp hz with HH | HH
    · obtain ⟨t,ht⟩ := low HH
      have heq := a.injective (ht.trans vv)
      have hi := congrArg Fin.val heq; change t.val = h+j.val at hi; omega
    · obtain ⟨t,ht⟩ := high HH; exact (sep _ _).ne (ht.trans vv).symm
  choose tr htr hD hasL hasR hasM using fun i => bank_gap_placements I DJ D indD h k a b sep haD hbD i
  let F : LocalTransports G α (D.card+(h+h)) k := {
    pads := pads, D := D, exterior := fun _ hx => enum_onto K hK (mem_union_left _ hx),
    e := h+h, test := test,
    testIn := fun j => enum_onto K hK (mem_union_right _ (enum_mem V hV j)),
    m := m, source := Ms,
    disjoint := fun d j he => by
      have H : I (a (bankMark h k j)) ∈ K := (he.trans (ma j)) ▸ enum_mem K hK d
      exact (mem_union.mp H).elim (offa _).1 (avoidM j),
    orderTest := fun g hp i j i' j' h1 h2 hh => bank_marker_order I J hk u ord hl hr a b sep haJ hbJ g.val g.property
      (fun z hz => by obtain ⟨t,ht⟩ := getTest z hz; rw [← ht]; exact hp t) h1 h2 hh,
    tr := fun i => ⟨tr i,htr i⟩,
    fixes := fun i j => by
      rcases mem_union.mp (enum_mem K hK j) with HD | HV
      · exact hD i _ HD
      · obtain ⟨z,hz,He⟩ := mem_map.mp HV; rw [← He]
        rcases mem_union.mp hz with HH | HH
        · obtain ⟨t,rfl⟩ := low HH; exact hasL i t
        · obtain ⟨t,rfl⟩ := high HH; exact hasR i t,
    sends := fun i j => by rw [sa,ma]; exact hasM i j }
  refine ⟨F,rfl,?_,?_,?_⟩
  · intro x hx j he
    have H : F.pads j ∈ U := he ▸ hx
    rcases mem_union.mp (enum_mem K hK j) with hd | hv
    · exact Finset.disjoint_left.mp disDU hd H
    · obtain ⟨z,hz,He⟩ := mem_map.mp hv; exact (padOff hz).2 (He.symm ▸ H)
  · intro x hx i j he
    have H : I (bankMarker a b i j) ∈ U := (he.trans (sa i j)) ▸ hx
    unfold bankMarker at H; split at H <;> first | exact (offa _).2 H | exact (offb _).2 H
  · intro x hx i j
    apply Iff.trans _ (cut x hx i j)
    apply not_congr; constructor
    · rintro ⟨g,hgTest,hgx,hgm⟩
      refine ⟨g.val,g.property,hgx,?_,?_⟩
      · intro z hz; obtain ⟨t,ht⟩ := getTest z hz; rw [← ht]; exact hgTest t
      · change g.val (Ms i j.castSucc)=Ms i j.succ at hgm
        rw [sa,sa] at hgm
        exact hgm
    · rintro ⟨g,hg,hgx,hgTest,hgm⟩
      refine ⟨⟨g,hg⟩,?_,hgx,?_⟩
      · intro t; obtain ⟨z,hz,ht⟩ := testSource t; rw [← ht]; exact hgTest z hz
      · change g (Ms i j.castSucc)=Ms i j.succ
        rw [sa,sa]
        exact hgm

#print axioms realized_bank_frame
end KiwiLean.R418
```

## `KiwiLean/R418/PatchBankProof.lean`

```lean
import KiwiLean.R418.PersistentProfile
import KiwiLean.R418.BankFrame

/-! From the explicit singleton conclusion of the BL cut theorem to
§4's local tuple and set frames. No finite global shuffle code, padding
count, order on markers, or per-gap orbit injection is supplied as a
hypothesis. This does not formalize BL or BBH. -/
namespace KiwiLean.R418

open Finset
variable {ι α : Type*} [LinearOrder ι] {G : Subgroup (Equiv.Perm α)}

/-- All representatives use the same permanent pad width and independently
choosable words, even if the left/right cuts and the distinguishing arities
of their individual entries are completely different. -/
theorem construct_patch_transports [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι]
    (I : ι ↪ α) (D U : Finset α) (disDU : Disjoint D U)
    (E : Finset ι) (indD : OrbitIndiscernibleOn G I (↑E : Set ι)ᶜ D)
    (ind0 : OrbitIndiscernibleOn G I Set.univ ∅)
    (ntot : ∃ (n : ℕ) (w : Fin n ↪o ι), (∀ j, w j ∈ (Set.univ : Set ι)) ∧
      ∃ σ : Equiv.Perm (Fin n), ¬MatchOrbit G ∅ (I ∘ w) ((I ∘ w) ∘ σ))
    (persist : ∀ x ∈ U, x ∈ PersistentPatch G (I : ι → α))
    (profile : ∀ x : U, SplitProfile G (I : ι → α) x.val) :
    ∃ b : ℕ, ∀ k : ℕ, 0 < k → ∃ F : LocalTransports G α b k, F.D = D ∧
      (∀ x ∈ U, ∀ j, x ≠ F.pads j) ∧ (∀ x ∈ U, ∀ i j, x ≠ F.source i j) ∧
      ∀ x ∈ U, ∀ i j, CutChange G F.test (F.source i) j x ↔ j = i := by
  classical
  obtain ⟨m,u,order⟩ := robust_order_witness I Set.univ ∅ ind0 ntot
  let L (x : U) := (profile x).L
  let R (x : U) := (profile x).R
  have sides (x : U) := (profile x).sides (persist x x.property)
  have tests (x : U) : ∃ (n : ℕ) (r : Fin n), ∀ p q : Fin n ↪o ι, (∀ j, p j ∈ L x ∪ R x) →
      (∀ j, q j ∈ L x ∪ R x) → leftCount (L x) p = r.val → leftCount (L x) q = r.val+1 →
      ¬MatchOrbit G {x.val} (I ∘ p) (I ∘ q) := by
    obtain ⟨l,hl⟩ := (sides x).1
    obtain ⟨r,hr⟩ := (sides x).2.1
    have hL : ((L x ∪ R x) ∩ L x).Infinite := (Set.Iio_infinite l).mono (by
      intro a ha; have H := (profile x).lower (le_of_lt ha) hl; exact ⟨Or.inl H,H⟩)
    have hR : ((L x ∪ R x) \ L x).Infinite := (Set.Ioi_infinite r).mono (by
      intro a ha; have H := (profile x).upper (le_of_lt ha) hr
      exact ⟨Or.inr H,fun HH => (Set.disjoint_left.mp (profile x).separated) HH H⟩)
    exact adjacent_cut_witness I x.val (L x ∪ R x) (L x) hL hR (profile x).same (sides x).2.2
  choose width rank split using tests
  let h := max m (univ.sup width)
  have hwide (x : U) : width x ≤ h := (le_sup (mem_univ x)).trans (le_max_right ..)
  let bad := D ∪ U
  let A := (bad.finite_toSet.preimage_embedding I).toFinset
  let avoid := E ∪ A
  have off (z : ι) (hz : z ∉ avoid) : z ∉ E ∧ I z ∉ D ∧ I z ∉ U := by
    have hb : I z ∉ bad := fun hmem => hz (mem_union_right _ ((bad.finite_toSet.preimage_embedding I).mem_toFinset.mpr hmem))
    exact ⟨fun H => hz (mem_union_left _ H),fun H => hb (mem_union_left _ H),fun H => hb (mem_union_right _ H)⟩
  refine ⟨D.card+(h+h),?_⟩
  intro k hk
  obtain ⟨a,b,ha,hb,sep⟩ := common_extreme_banks L R (fun x => (profile x).lower) (fun x => (profile x).upper)
    (fun x => (sides x).1) (fun x => (sides x).2.1) avoid (bankSize h k)
  apply realized_bank_frame I D U (↑E : Set ι)ᶜ Set.univ indD hk u order (u.isLt.le.trans (le_max_left ..)) ((Nat.sub_le ..).trans (le_max_left ..)) a b sep
    (fun j => (off _ (ha j).1).1) (fun j => (off _ (hb j).1).1) (fun _ => trivial) (fun _ => trivial)
    (fun j => (off _ (ha j).1).2) (fun j => (off _ (hb j).1).2) disDU
  · intro x hx i j
    let z : U := ⟨x,hx⟩
    apply bank_unique_cut I x (L z ∪ R z) (L z) (profile z).same (rank z) (split z)
      ((rank z).isLt.le.trans (hwide z)) ((Nat.sub_le ..).trans (hwide z)) a b sep _ _ i j
    · intro v; exact ⟨Or.inl ((ha v).2 z),(ha v).2 z⟩
    · intro v; exact ⟨Or.inr ((hb v).2 z),fun H => (Set.disjoint_left.mp (profile z).separated) H ((hb v).2 z)⟩

#print axioms construct_patch_transports
end KiwiLean.R418
```

## `KiwiLean/R418/QuantitativePatch.lean`

```lean
import KiwiLean.R418.PatchBankProof
import KiwiLean.R418.FrameBounds

/-! R418 Lemma 1 from the specified model-theoretic hypotheses, directly
for distinct local tuple or set representatives in the original group
action. No global-shuffle inequality, preassigned local type bound or
endpoint-limit hypothesis is included. This is not the full Cameron limit
theorem: the external structural theorems and later sections are separate. -/
namespace KiwiLean.R418

open Finset Filter
open scoped NNReal ENNReal Pointwise

variable {ι α : Type*} [LinearOrder ι] [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι]
    [Infinite α] {G : Subgroup (Equiv.Perm α)}

/-- The order/singleton inputs to the shuffle, factored to emphasize that
neither a counting estimate, nor the existence of the jointly encoded
configurations, is an assumption. -/
structure PatchSequence (G : Subgroup (Equiv.Perm α)) (I : ι ↪ α) where
  ind : OrbitIndiscernibleOn G I Set.univ ∅
  notSet : ∃ (n : ℕ) (w : Fin n ↪o ι), (∀ j, w j ∈ (Set.univ : Set ι)) ∧
      ∃ σ : Equiv.Perm (Fin n), ¬MatchOrbit G ∅ (I ∘ w) ((I ∘ w) ∘ σ)
  triviality : CofiniteIndiscernibleTriviality G I
  cut : ∀ x ∈ PersistentPatch G (I : ι → α), SplitProfile G (I : ι → α) x

/-- Labelled Lemma 1: a collection of distinct local tuple orbits is
bounded by the *global* labelled lower root rate with exact marker entropy. -/
theorem tuple_patch_estimate (I : ι ↪ α) (seq : PatchSequence G I) (D : Finset α)
    (out : ∀ x ∈ D, x ∉ PersistentPatch G (I : ι → α))
    (oligo : ∀ m : ℕ, Finite (TupleOrbits G α m)) {n t : ℕ} (hn : 0 < n)
    (rep : Fin t → Fin n ↪ α) (inside : ∀ a j, rep a j ∈ PersistentPatch G (I : ι → α))
    (apart : ∀ a c (g : G), (∀ x ∈ D, g • x = x) → (∀ j, g • rep a j = rep c j) → a = c)
    (finite : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤) :
    (t:ℝ)/(n.factorial:ℝ) ≤ markerEntropy n *
      ((liminf (rootRate (tupleOrbitSeq G α)) atTop).toNNReal : ℝ)^(n+1) := by
  classical
  let U := univ.biUnion (fun a => univ.map (rep a))
  have here (a : Fin t) (j : Fin n) : rep a j ∈ U :=
    mem_biUnion.mpr ⟨a,mem_univ _,mem_map_of_mem (rep a) (mem_univ j)⟩
  have per (x : α) (hx : x ∈ U) : x ∈ PersistentPatch G (I : ι → α) := by
    obtain ⟨a,_,hh⟩ := mem_biUnion.mp hx; obtain ⟨j,_,rfl⟩ := mem_map.mp hh; exact inside _ _
  have dis : Disjoint D U := disjoint_left.mpr (fun x hd hu => out x hd (per x hu))
  obtain ⟨E,hE⟩ := finite_exterior_deletion I seq.triviality D out
  obtain ⟨b,bank⟩ := construct_patch_transports I D U dis E hE seq.ind seq.notSet per (fun x => seq.cut _ (per _ x.property))
  apply tuple_patch_bound_of_frames oligo hn b t _ finite
  intro k hk
  obtain ⟨F,hD,off,offM,cut⟩ := bank k hk
  exact ⟨F.tupleFrame rep (fun a j => off _ (here a j)) (fun a j => offM _ (here a j))
    (fun a j => cut _ (here a j)) (by simpa only [hD] using apart)⟩

/-- Ordinary Lemma 1: the same permanent-pads construction counts
unlabelled local set orbits, with no factorial charge for marker order. -/
theorem set_patch_estimate [DecidableEq α] (I : ι ↪ α) (seq : PatchSequence G I) (D : Finset α)
    (out : ∀ x ∈ D, x ∉ PersistentPatch G (I : ι → α))
    (oligo : ∀ m : ℕ, Finite (SetOrbits G α m)) {n t : ℕ} (hn : 0 < n)
    (rep : Fin t → Set.powersetCard α n) (inside : ∀ a x, x ∈ (rep a).val → x ∈ PersistentPatch G (I : ι → α))
    (apart : ∀ a c (g : G), (∀ x ∈ D, g • x = x) → g • rep a = rep c → a = c)
    (finite : liminf (rootRate (setOrbitSeq G α)) atTop ≠ ⊤) :
    (t:ℝ) ≤ markerEntropy n * ((liminf (rootRate (setOrbitSeq G α)) atTop).toNNReal : ℝ)^(n+1) := by
  classical
  let U := univ.biUnion (fun a => (rep a).val)
  have here (a : Fin t) {x : α} (hx : x ∈ (rep a).val) : x ∈ U := mem_biUnion.mpr ⟨a,mem_univ _,hx⟩
  have per (x : α) (hx : x ∈ U) : x ∈ PersistentPatch G (I : ι → α) := by
    obtain ⟨a,_,hh⟩ := mem_biUnion.mp hx; exact inside _ _ hh
  have dis : Disjoint D U := disjoint_left.mpr (fun x hd hu => out x hd (per x hu))
  obtain ⟨E,hE⟩ := finite_exterior_deletion I seq.triviality D out
  obtain ⟨b,bank⟩ := construct_patch_transports I D U dis E hE seq.ind seq.notSet per (fun x => seq.cut _ (per _ x.property))
  apply set_patch_bound_of_frames oligo hn b t _ finite
  intro k hk
  obtain ⟨F,hD,off,offM,cut⟩ := bank k hk
  exact ⟨F.setFrame rep (fun a _ hh => off _ (here a hh)) (fun a _ hh => offM _ (here a hh))
    (fun a _ hh => cut _ (here a hh)) (by
      intro a c g fix move
      apply apart a c g (fun x hx=>fix x (hD.symm ▸ hx))
      apply Set.powersetCard.eq_iff_subset.mpr
      intro x hx
      change x ∈ g • (rep a).val at hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_smul_finset.mp hx
      rw [←move]
      exact Finset.smul_mem_smul_finset hy)⟩

#print axioms tuple_patch_estimate
#print axioms set_patch_estimate
end KiwiLean.R418
```

## `KiwiLean/R418/QuantitativeComponent.lean`

```lean
import KiwiLean.R418.OrbitAllowances
import KiwiLean.R418.QuantitativePatch
import KiwiLean.R418.ContactCriterion

/-! Sections 3–5 connected end to end from singleton model-theoretic
inputs. The complete finite-exterior colour bounds are actual integers
from the two original global liminf values, not unspecified K(n)'s. -/
namespace KiwiLean.R418

open Finset Filter
open scoped NNReal ENNReal Pointwise
variable {ι α : Type*} [LinearOrder ι] [Nonempty ι] [NoMinOrder ι] [NoMaxOrder ι]
    [Infinite α] {G : Subgroup (Equiv.Perm α)}

/-- Pigeonhole form of the exact quantitative labelled bound. In arity
zero there is one empty tuple; no marker estimate at n=0 is assumed. -/
theorem quantified_tuple_palette (I : ι ↪ α) (seq : PatchSequence G I)
    (oligo : ∀ m : ℕ, Finite (TupleOrbits G α m))
    (finite : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤) (n : ℕ) :
    PatchBound G (PersistentPatch G I) n (tupleAllowance G α n) := by
  classical
  intro D hD f
  by_cases hn : n = 0
  · subst n; refine ⟨0,1,by change (0 : Fin 2)≠1; decide,1,G.one_mem,by simp,fun j => Fin.elim0 j⟩
  · by_contra! h
    have B := tuple_patch_estimate I seq D hD oligo (Nat.pos_of_ne_zero hn) (fun i => (f i).val)
      (fun i j => (f i).property j) (fun a c g fix move => by
        by_contra hc; exact h a c hc ⟨g.val,g.property,fix,move⟩) finite
    have pos : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    have B' := (div_le_iff₀ pos).mp B
    rw [tupleAllowance,ite_eq_right hn,Nat.cast_add,Nat.cast_one] at B'
    exact (Nat.lt_floor_add_one _).not_ge B'

/-- Pigeonhole form for finite *unlabelled* sets, with precisely the same
finite-parameter orbit relation used by `unlabelled_component_palette`. -/
theorem quantified_set_palette [DecidableEq α] (I : ι ↪ α) (seq : PatchSequence G I)
    (oligo : ∀ m : ℕ, Finite (SetOrbits G α m))
    (finite : liminf (rootRate (setOrbitSeq G α)) atTop ≠ ⊤) (n : ℕ) :
    ConfigBound G (fun x : Set.powersetCard α n => x.val) (PersistentPatch G I) (setAllowance G α n) := by
  classical
  intro D hD f inside
  by_cases hn : n = 0
  · subst n; refine ⟨0,1,by change (0 : Fin 2)≠1; decide,1,G.one_mem,by simp,?_⟩
    rw [one_smul]; apply Subtype.ext
    exact (card_eq_zero.mp (f 0).property).trans (card_eq_zero.mp (f 1).property).symm
  · by_contra! h
    have B := set_patch_estimate I seq D hD oligo (Nat.pos_of_ne_zero hn) f inside (fun a c g fix move => by
      by_contra hc; exact h a c hc ⟨g.val,g.property,fix,move⟩) finite
    rw [setAllowance,ite_eq_right hn,Nat.cast_add,Nat.cast_one] at B
    exact (Nat.lt_floor_add_one _).not_ge B

/-- The nontrivial components compress into a single patch. Neither a
uniform local-count hypothesis nor the contact alternative is a premise:
both have already been derived for this permutation action. -/
theorem compresses_from_singleton_inputs (F : Set (ι ↪ α))
    (invariant : ∀ (I : ι ↪ α), I ∈ F → ∀ g ∈ G, I.trans g.toEmbedding ∈ F)
    (seq : ∀ I ∈ F, PatchSequence G I) (oneCut : ∀ I ∈ F, OneCutProfiles G I)
    (triv : ∀ I ∈ F, EndlessTrivial G I) (dp : ∀ I ∈ F, ∀ J ∈ F, NoDoubleBreak G I J)
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n))
    (finite : liminf (rootRate (tupleOrbitSeq G α)) atTop ≠ ⊤)
    {I₀ : ι ↪ α} (hI₀ : I₀ ∈ F) {r : α} (hr : r ∈ PersistentPatch G (I₀ : ι → α)) :
    CompressesInto G (SeqPatches G F)
      {v | Relation.ReflTransGen (CommonPatch (SeqPatches G F)) r v} :=
  compresses_of_triviality_contact F invariant (fun I hi => (seq I hi).triviality)
    (fun I hi J hj => persistent_contact I J (oneCut I hi) (oneCut J hj) (triv I hi) (triv J hj) (dp I hi J hj))
    (tupleAllowance G α) (fun I hi n => quantified_tuple_palette I (seq I hi) oligo finite n) hI₀ hr

#print axioms quantified_tuple_palette
#print axioms quantified_set_palette
#print axioms compresses_from_singleton_inputs
end KiwiLean.R418
```
