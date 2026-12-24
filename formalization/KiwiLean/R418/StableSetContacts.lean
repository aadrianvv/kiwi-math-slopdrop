import KiwiLean.R418.StableIndiscernibleSets
import KiwiLean.R418.IndiscernibleSetSupport
import KiwiLean.R418.StableQuotientReduction
import KiwiLean.R418.StronglyMinimalOrbitGeometry

/-! Any infinite orbit-invariant region of a stable finite-growth action contains
a real integer-indexed indiscernible *set*. Every single additional parameter can
be deleted from its indexing at cost at most one position for all finite unordered
words, not just for unary types. In a closed transposition-free action, a genuinely
external such parameter must exist on each of these sets. -/
namespace KiwiLean.R418.CanonicalLayers
open Finset Filter StronglyMinimalAction
universe u
variable {α:Type u}

private theorem tuple_inj_test (v:ℤ→α) (h:∀n,∀q:Fin n↪oℤ,Function.Injective (v∘q)):
    Function.Injective v := by
  have two {i j:ℤ} (ij:i<j):v i≠v j:=by
    let r:Fin 2→ℤ:=![i,j]
    have sm:StrictMono r:=by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro t; obtain rfl:=Subsingleton.elim t (0:Fin 1); exact ij
    exact (h 2 (OrderEmbedding.ofStrictMono r sm)).ne (by decide:(0:Fin 2)≠1)
  intro i j eq; apply le_antisymm <;> apply le_of_not_gt
  · intro ji; exact two ji eq.symm
  · intro ij; exact two ij eq

/-- Not a supplied indiscernible family: one can realize it inside *any* infinite
set that is invariant over the finite parameter base (in particular any unary
definable region over that base). -/
theorem exists_set_inside_stable_region [Infinite α] [DecidableEq α] (G:Subgroup (Equiv.Perm α))
    (oligo:∀n,Finite (TupleOrbits G α n)) (low:liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤)
    (st:TheoryStableByOrder (actionLanguage G) ((actionLanguage G).completeTheory α))
    (D:Finset α) (W:Set α) (large:W.Infinite) (inv:∀g:G,Fixes G D g→∀x,x∈W↔g.val x∈W):
    ∃I:ℤ↪α, (∀i,I i∈W) ∧ SetIndiscernible G (Set.range I) D := by
  classical
  let P (n:ℕ) (s:Fin n→Fin 1→α):=Function.Injective (fun i=>s i 0) ∧ ∀i,s i 0∈W
  have pass (n:ℕ) (a b:Fin n→Fin 1→α) (g:G) (fg:Fixes G D g) (mv:∀i j,g.val (a i j)=b i j) (ok:P n a):P n b:=by
    refine ⟨fun i j e=>ok.1 (g.val.injective ((mv i 0).trans (e.trans (mv j 0).symm))),?_⟩
    intro i; rw [←mv]; exact (inv g fg _).mp (ok.2 i)
  let : Infinite W:=large.to_subtype
  obtain ⟨v,ind,all⟩:=hereditary_tuple_row_em G oligo D 1 P (fun n a b g fg mv=>
    ⟨pass n a b g fg mv,pass n b a g⁻¹ (fixes_inv G fg) (fun i j=>g.val.symm_apply_eq.mpr (mv i j).symm)⟩)
    (fun _ _ _ e h=>⟨h.1.comp e.injective,fun i=>h.2 (e i)⟩)
    (fun n=>⟨fun i _=>((Infinite.natEmbedding W) i.val).val,
      Subtype.val_injective.comp ((Infinite.natEmbedding W).injective.comp Fin.val_injective),fun i=>((Infinite.natEmbedding W) i.val).property⟩)
  let I:ℤ↪α:=⟨fun i=>v i 0,tuple_inj_test _ (fun n q=>(all n q).1)⟩
  have inside (i:ℤ):I i∈W:=by
    let q:Fin 1↪oℤ:=OrderEmbedding.ofStrictMono (fun _=>i) (fun a b h=>(h.ne (Subsingleton.elim a b)).elim)
    exact (all 1 q).2 0
  have ordered:OrbitIndiscernibleOn G I Set.univ D:=by
    intro n p q _ _
    obtain ⟨g,fg,mv⟩:=ind n p q; exact ⟨g.val,g.property,fg,fun i=>mv i 0⟩
  exact ⟨I,inside,set_indisc_range_of_words I (stable_row_all_finite_words G oligo low st D I ordered)⟩

/-- The survivor row is freely reorderable in all arities over every one newly
named real. There is only *one* exceptional row position for the whole family of
all tuple predicates, and no countability condition on the original degree. -/
theorem single_deletion_for_unordered_words [Infinite α] [DecidableEq α] (G:Subgroup (Equiv.Perm α))
    (oligo:∀n,Finite (TupleOrbits G α n)) (low:liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤)
    (st:TheoryStableByOrder (actionLanguage G) ((actionLanguage G).completeTheory α))
    (D:Finset α) (I:ℤ→α) (ind:OrbitIndiscernibleOn G I Set.univ D) (y:α):
    ∃e:Option ℤ, ∀n,∀p q:Fin n↪{t:ℤ // some t≠e},
      MatchOrbit G (insert y D) (fun i=>I (p i).val) (fun i=>I (q i).val) := by
  classical
  let P (i:ℤ) (_:Fin 1):=I i
  have row:TupleRowIndiscernible G D P:=by
    intro n p q
    obtain ⟨g,hg,fg,move⟩:=ind n p q (fun _=>Set.mem_univ _) (fun _=>Set.mem_univ _)
    exact ⟨⟨g,hg⟩,fg,fun i _=>move i⟩
  obtain ⟨e,good⟩:=tuple_row_one_exception_of_no_unary G oligo low (no_unary_halfgraphs_of_stability G st) D P row y
  let A:={t:ℤ // some t≠e}
  have free (t:ℤ) (off:t∉e.toFinset):some t≠e:=by
    cases e with
    | none => exact nofun
    | some a => intro h; exact off (by simpa only [Option.toFinset_some,mem_singleton] using Option.some.inj h)
  let : NoMinOrder A:=⟨fun x=>by
    obtain ⟨t,lt,off⟩:=((Set.Iio_infinite x.val).sdiff e.toFinset.finite_toSet).nonempty
    exact ⟨⟨t,free _ off⟩,lt⟩⟩
  let : NoMaxOrder A:=⟨fun x=>by
    obtain ⟨t,gt,off⟩:=((Set.Ioi_infinite x.val).sdiff e.toFinset.finite_toSet).nonempty
    exact ⟨⟨t,free _ off⟩,gt⟩⟩
  let : Nonempty A:=by
    obtain ⟨t,off⟩:=e.toFinset.finite_toSet.infinite_compl.nonempty; exact ⟨⟨t,free _ off⟩⟩
  let : Infinite A:=NoMaxOrder.infinite
  let J (i:A):=I i.val
  have ord:OrbitIndiscernibleOn G J Set.univ (insert y D):=by
    intro n p q _ _; obtain ⟨g,fg,mv⟩:=good n p q; exact ⟨g.val,g.property,fg,fun i=>mv i 0⟩
  exact ⟨e,stable_row_all_finite_words G oligo low st (insert y D) J ord⟩

/-- Some individual outsider breaks the indiscernible set, or else a literal
isolated transposition has already been found in the closed original action. -/
theorem external_point_of_twin_free [Infinite α] [DecidableEq α] (G:Subgroup (Equiv.Perm α)) (A:Set α) [Infinite A]
    (oligo:∀n,Finite (TupleOrbits G α n)) (low:liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤)
    (closed:finiteAgreementClosure G=G) (twin:∀x y:α, SwapPair G x y→x=y) (ind:SetIndiscernible G A ∅):
    ∃y∉A,¬SetIndiscernible G A {y} := by
  classical
  by_contra! insist
  obtain ⟨a,b,ab⟩:=exists_pair_ne A
  let p:=Equiv.swap a b
  let inc:A↪α:=Function.Embedding.subtype _
  let g:=p.viaEmbedding inc
  have hg:g∈G:=closed ▸ indiscernible_set_supports_symmetric G A oligo low ind insist p
  apply ab; apply Subtype.ext
  apply twin a.val b.val
  have hit (x:A):g x.val=(p x).val:=p.viaEmbedding_apply inc x
  refine ⟨⟨g,hg⟩,(hit a).trans (congrArg Subtype.val (Equiv.swap_apply_left a b)),
    (hit b).trans (congrArg Subtype.val (Equiv.swap_apply_right a b)),?_⟩
  intro t ta tb
  by_cases z:t∈A
  · let x:A:=⟨t,z⟩
    exact (hit x).trans (congrArg Subtype.val (Equiv.swap_apply_of_ne_of_ne (fun h:x=a=>ta (congrArg Subtype.val h)) (fun h:x=b=>tb (congrArg Subtype.val h))))
  · exact p.viaEmbedding_apply_of_notMem inc t (by rintro ⟨x,h⟩; exact z (h ▸ x.property))

#print axioms exists_set_inside_stable_region
#print axioms single_deletion_for_unordered_words
#print axioms external_point_of_twin_free
end KiwiLean.R418.CanonicalLayers
