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
