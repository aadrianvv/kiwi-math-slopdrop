import KiwiLean.R418.SetIndiscernible
import KiwiLean.R418.TupleUnaryCut
import KiwiLean.R418.OwnPersistentPatch
import KiwiLean.R418.ModelTupleOrders
import Mathlib.Data.Finset.Option

/-! No nonexistent stability API is used: a non-total ordered row belongs to its own
persistent patch, but the verified one-point deletion theorem eliminates that patch
even over an arbitrary finite named base. Hence the stable finite-rate residual
has actual infinite freely reorderable sets, and a single new real can spoil
unordered indiscernibility at at most one row position. -/
namespace KiwiLean.R418.CanonicalLayers
open Finset Filter FirstOrder
open scoped FirstOrder
universe u
variable {α:Type u}

theorem no_unary_halfgraphs_of_stability [Nonempty α] (G:Subgroup (_root_.Equiv.Perm α))
    (st:TheoryStableByOrder (actionLanguage G) ((actionLanguage G).completeTheory α)):
    ∀k (ψ:(actionLanguage G).Formula (Fin 0 ⊕ Fin k ⊕ Fin 1)),¬SingletonHalfGraphs G ψ := by
  intro k ψ half
  apply st k 1 ψ
  intro n
  obtain ⟨s,h⟩:=half n
  choose t ht using h
  exact ⟨FirstOrder.Language.Theory.ModelType.of _ _,t,fun j _=>s j,ht⟩

private theorem named_match_empty {G:Subgroup (_root_.Equiv.Perm α)} (D:Finset α)
    {τ:Type*} {v w:τ→α} : MatchOrbit (namedStabilizer G D) ∅ v w ↔ MatchOrbit G D v w :=
  ⟨fun ⟨g,hg,_,mv⟩=>⟨g,hg.1,hg.2,mv⟩,fun ⟨g,hg,fg,mv⟩=>⟨g,⟨hg,fg⟩,by simp,mv⟩⟩

private theorem sort_word {ι:Type*} [LinearOrder ι] {n:ℕ} (p:Fin n↪ι):
    ∃ (a:Fin n↪oι) (σ:_root_.Equiv.Perm (Fin n)),(p:Fin n→ι)=a∘σ := by
  classical
  let S:=univ.map p
  have h:S.card=n:=by simp [S]
  let e:=S.orderIsoOfFin h
  let f (i:Fin n):S:=⟨p i,mem_map_of_mem p (mem_univ i)⟩
  let b:Fin n≃S:=_root_.Equiv.ofBijective f ⟨fun i j he=>p.injective (congrArg Subtype.val he),by
    rintro ⟨v,hv⟩; obtain ⟨i,_,rfl⟩:=mem_map.mp hv; exact ⟨i,rfl⟩⟩
  refine ⟨S.orderEmbOfFin h,b.trans e.symm.toEquiv,funext (fun i=>?_)⟩
  exact (congrArg Subtype.val (e.apply_symm_apply (b i))).symm

/-- All permuted finite subtuples of an endless previously ordered-indiscernible
row are genuinely transported over its complete finite base. -/
theorem stable_row_all_finite_words {ι:Type*} [LinearOrder ι] [Infinite ι] [NoMinOrder ι] [NoMaxOrder ι]
    [Infinite α] [DecidableEq α] (G:Subgroup (_root_.Equiv.Perm α)) (oligo:∀n,Finite (TupleOrbits G α n))
    (low:liminf (rootRate (tupleOrbitSeq G α)) atTop≠⊤)
    (st:TheoryStableByOrder (actionLanguage G) ((actionLanguage G).completeTheory α))
    (D:Finset α) (I:ι→α) (ind:OrbitIndiscernibleOn G I Set.univ D) :
    ∀n,∀p q:Fin n↪ι,MatchOrbit G D (I∘p) (I∘q) := by
  classical
  let H:=namedStabilizer G D
  have hi:OrbitIndiscernibleOn H I Set.univ ∅:=fun n p q hp hq=>(named_match_empty D).mpr (ind n p q hp hq)
  have no:¬NotAnIndiscernibleSet H I:=by
    intro non
    let i:ι:=Classical.arbitrary ι
    have stuck:=sequence_in_own_persistent_patch I hi non i
    let P (j:ι) (_:Fin 1):=I j
    have row:TupleRowIndiscernible G D P:=by
      intro n p q
      obtain ⟨g,hg,fix,move⟩:=ind n p q (fun _=>Set.mem_univ _) (fun _=>Set.mem_univ _)
      exact ⟨⟨g,hg⟩,fix,fun j _=>move j⟩
    obtain ⟨e,good⟩:=tuple_row_one_exception_of_no_unary G oligo low (no_unary_halfgraphs_of_stability G st) D P row (I i)
    apply stuck e.toFinset
    intro n p q hp hq
    have free (t:ι) (off:t∉e.toFinset):some t≠e:=by
      cases e with
      | none => exact nofun
      | some a => intro h; exact off (by simpa only [Option.toFinset_some,mem_singleton] using Option.some.inj h)
    let pp:Fin n↪o {t:ι // some t≠e}:=OrderEmbedding.ofStrictMono (fun j=>⟨p j,free _ (hp j)⟩) (fun _ _ h=>p.strictMono h)
    let qq:Fin n↪o {t:ι // some t≠e}:=OrderEmbedding.ofStrictMono (fun j=>⟨q j,free _ (hq j)⟩) (fun _ _ h=>q.strictMono h)
    obtain ⟨g,fg,mv⟩:=good n pp qq
    exact ⟨g.val,⟨g.property,fun d hd=>fg d (mem_insert_of_mem hd)⟩,
      fun x hx=>mem_singleton.mp hx ▸ fg _ (mem_insert_self _ _),fun j=>mv j 0⟩
  have allp {n:ℕ} (a:Fin n↪oι) (σ:_root_.Equiv.Perm (Fin n)):MatchOrbit G D (I∘a) ((I∘a)∘σ):=by
    apply (named_match_empty D).mp
    by_contra miss
    exact no ⟨n,a,σ,miss⟩
  intro n p q
  obtain ⟨a,σ,ha⟩:=sort_word p
  obtain ⟨b,τ,hb⟩:=sort_word q
  rw [ha,hb]
  exact (allp a σ).symm.trans ((ind n a b (fun _=>Set.mem_univ _) (fun _=>Set.mem_univ _)).trans (allp b τ))

theorem set_indisc_range_of_words {ι:Type*} {G:Subgroup (_root_.Equiv.Perm α)} {D:Finset α}
    (I:ι↪α) (h:∀n,∀p q:Fin n↪ι,MatchOrbit G D (I∘p) (I∘q)):SetIndiscernible G (Set.range I) D := by
  let e:=_root_.Equiv.ofInjective I I.injective
  intro n p q
  let a:=p.trans e.symm.toEmbedding; let b:=q.trans e.symm.toEmbedding
  have ma (j:Fin n):I (a j)=(p j).val:=congrArg Subtype.val (e.apply_symm_apply _)
  have mb (j:Fin n):I (b j)=(q j).val:=congrArg Subtype.val (e.apply_symm_apply _)
  obtain ⟨g,hg,fix,move⟩:=h n a b
  exact ⟨g,hg,fix,fun j=>(congrArg g (ma j).symm).trans ((move j).trans (mb j))⟩

#print axioms stable_row_all_finite_words
#print axioms set_indisc_range_of_words
end KiwiLean.R418.CanonicalLayers
