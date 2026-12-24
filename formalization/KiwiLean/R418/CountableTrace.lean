import KiwiLean.R418.ActualOrbitExtension
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Finset.Lattice.Fold

/-! Countable reduction for arbitrary infinite degree. Grow a countable set containing
representatives of every finite orbit and closed under the *particular* global finite-tuple
transporters chosen on its own points, and their inverses. The induced setwise stabilizer
therefore realizes every true ambient finite match; elementarity and closure of G are not assumed. -/
namespace KiwiLean.R418
open Finset
variable {α : Type*}

private noncomputable def selectedTransport (G : Subgroup (Equiv.Perm α)) {n : ℕ} (a b : Fin n→α) : G := by
  classical
  exact if h : ∃g:G,∀i,g.val (a i)=b i then h.choose else 1

private theorem selectedTransport_spec (G : Subgroup (Equiv.Perm α)) {n : ℕ} (a b : Fin n→α)
    (yes : ∃g:G,∀i,g.val (a i)=b i) (i : Fin n) : (selectedTransport G a b).val (a i)=b i := by
  simp only [selectedTransport,dite_eq_left yes]; exact yes.choose_spec i

private abbrev MoveAddress (S : Set α) := (Σ n : ℕ, (Fin n→S) × (Fin n→S)) × S × Bool

private noncomputable def movePoint (G : Subgroup (Equiv.Perm α)) (S : Set α) (w : MoveAddress S) : α :=
  let g := selectedTransport G (Subtype.val ∘ w.1.2.1) (Subtype.val ∘ w.1.2.2)
  if w.2.2 then g.val.symm w.2.1.val else g.val w.2.1.val

private noncomputable def countableStages [Infinite α] (G : Subgroup (Equiv.Perm α)) : ℕ→Set α
  | 0 => Set.range (Infinite.natEmbedding α) ∪ Set.range (fun p : Σ n : ℕ,TupleOrbits G α n × Fin n=>p.2.1.out p.2.2)
  | n+1 => countableStages G n ∪ Set.range (movePoint G (countableStages G n))

private theorem stages_countable [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) (n : ℕ) : (countableStages G n).Countable := by
  let : ∀n,Finite (TupleOrbits G α n) := oligo
  induction n with
  | zero => exact (Set.countable_range _).union (Set.countable_range _)
  | succ n ih =>
    let : Countable (countableStages G n) := ih.to_subtype
    exact ih.union (Set.countable_range _)

structure OrbitTrace (G : Subgroup (Equiv.Perm α)) where
  carrier : Set α
  countable : carrier.Countable
  infinite : carrier.Infinite
  covers : ∀ n (o : TupleOrbits G α n) i,o.out i∈carrier
  lift : ∀ n (a b : Fin n→carrier), (∃g:G,∀i,g.val (a i).val=(b i).val) →
    ∃g:G, (∀x,x∈carrier ↔ g.val x∈carrier) ∧ ∀i,g.val (a i).val=(b i).val

/-- Common countable subsystem for *all* original arities and parameters that lie in it. -/
theorem exists_countable_orbit_trace [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) : Nonempty (OrbitTrace G) := by
  classical
  let S := countableStages G
  let D : Set α := ⋃n,S n
  have stage (n) : S n⊆D := Set.subset_iUnion S n
  have monotoneS : Monotone S := monotone_nat_of_le_succ (fun _=>Set.subset_union_left)
  have low : Set.range (Infinite.natEmbedding α)⊆S 0 := Set.subset_union_left
  have cap {k} (p : Fin k→D) : ∃m,∀i,(p i).val∈S m := by
    choose num hn using fun i=> Set.mem_iUnion.mp (show (p i).val∈⋃ m,S m from (p i).property)
    exact ⟨univ.sup num,fun i=>monotoneS (le_sup (mem_univ i)) (hn i)⟩
  refine ⟨⟨D,Set.countable_iUnion (stages_countable G oligo),
    (Set.infinite_range_of_injective (Infinite.natEmbedding α).injective).mono (low.trans (stage 0)),?_,?_⟩⟩
  · intro n o i; exact stage 0 (Or.inr ⟨⟨n,o,i⟩,rfl⟩)
  · intro n a b existsMove
    let g := selectedTransport G (Subtype.val ∘ a) (Subtype.val ∘ b)
    have stable (x : D) : g.val x.val∈D ∧ g.val.symm x.val∈D := by
      obtain ⟨i,hi⟩ := cap a; obtain ⟨j,hj⟩ := cap b
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (show x.val∈⋃m,S m from x.property)
      let m := max (max i j) k
      let a' (t : Fin n) : S m := ⟨(a t).val,monotoneS ((le_max_left i j).trans (le_max_left _ _)) (hi t)⟩
      let b' (t : Fin n) : S m := ⟨(b t).val,monotoneS ((le_max_right i j).trans (le_max_left _ _)) (hj t)⟩
      let x' : S m := ⟨x.val,monotoneS (le_max_right _ _) hk⟩
      exact ⟨stage (m+1) (Or.inr ⟨⟨⟨n,a',b'⟩,x',false⟩,rfl⟩),stage (m+1) (Or.inr ⟨⟨⟨n,a',b'⟩,x',true⟩,rfl⟩)⟩
    exact ⟨g,fun x=>⟨fun hx=>(stable ⟨x,hx⟩).1,fun hx=>g.val.symm_apply_apply x ▸ (stable ⟨g.val x,hx⟩).2⟩,
      selectedTransport_spec G _ _ existsMove⟩

/-- Group on the trace induced by global permutations preserving that trace. -/
def traceAction (G : Subgroup (Equiv.Perm α)) (D : Set α) : Subgroup (Equiv.Perm D) where
  carrier := {h|∃g:G,∀x:D,(h x).val=g.val x.val}
  one_mem' := ⟨1,fun _=>rfl⟩
  mul_mem' {p q} hp hq := by
    obtain ⟨a,ha⟩ := hp; obtain ⟨b,hb⟩ := hq
    exact ⟨a*b,fun x=>(ha (q x)).trans (congrArg a.val (hb x))⟩
  inv_mem' {p} hp := by
    obtain ⟨a,ha⟩ := hp
    refine ⟨a⁻¹,fun x=>?_⟩
    apply a.val.injective
    exact (ha (p.symm x)).symm.trans ((congrArg Subtype.val (p.apply_symm_apply x)).trans (a.val.apply_symm_apply _).symm)

namespace OrbitTrace
variable {G : Subgroup (Equiv.Perm α)} (T : OrbitTrace G)

/-- Every ambient transporter of a finite pair has a transporter preserving the trace;
no arbitrary global element is presumed to preserve the entire countable carrier. -/
theorem local_move {n} (a b : Fin n→T.carrier) (move : ∃g:G,∀i,g.val (a i).val=(b i).val) :
    ∃h:traceAction G T.carrier,∀i,h.val (a i)=b i := by
  obtain ⟨g,keeps,ok⟩ := T.lift n a b move
  exact ⟨⟨g.val.subtypeEquiv keeps,g,fun _=>rfl⟩,fun i=>Subtype.ext (ok i)⟩

private def traceTupleMap (n : ℕ) : TupleOrbits (traceAction G T.carrier) T.carrier n → TupleOrbits G α n :=
  Quotient.map (fun v=>v.trans (Function.Embedding.subtype (·∈T.carrier))) (by
    rintro a b ⟨h,hh⟩; obtain ⟨g,hg⟩ := h.property
    exact ⟨g,Function.Embedding.ext (fun i=>(hg (b i)).symm.trans (congrArg Subtype.val (DFunLike.congr_fun hh i)))⟩)

/-- Exact, rank-by-rank labelled orbit inventory, not merely an upper bound or a growth limit. -/
noncomputable def tupleEquiv (n : ℕ) : TupleOrbits (traceAction G T.carrier) T.carrier n ≃ TupleOrbits G α n :=
  Equiv.ofBijective (T.traceTupleMap n) (by
    constructor
    · intro u v
      induction u using Quotient.inductionOn with
      | _ a =>
        induction v using Quotient.inductionOn with
        | _ b =>
          intro h
          obtain ⟨g,hg⟩ := Quotient.exact h
          obtain ⟨k,hk⟩ := T.local_move b a ⟨g,fun i=>DFunLike.congr_fun hg i⟩
          exact Quotient.sound ⟨k,Function.Embedding.ext hk⟩
    · intro o
      let v : Fin n ↪ T.carrier := ⟨fun i=>⟨o.out i,T.covers n o i⟩,fun _ _ h=>o.out.injective (congrArg Subtype.val h)⟩
      exact ⟨Quotient.mk _ v,o.out_eq⟩)

open scoped Pointwise
private lemma set_transport_iff {γ : Type*} [DecidableEq γ] (K : Subgroup (Equiv.Perm γ)) {n} (g : K)
    (a b : Set.powersetCard γ n) : g • a=b ↔ ∀x,x∈a → g.val x∈b := by
  constructor
  · intro eq x hx
    rw [←eq]; change g • x ∈ (g • a : Set.powersetCard γ n).val
    change g • x ∈ g • a.val; exact Finset.smul_mem_smul_finset hx
  · intro inside
    apply Set.powersetCard.eq_iff_subset.mpr
    intro x hx
    change x ∈ g • a.val at hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_smul_finset.mp hx
    exact inside y hy

private def traceSetMap [DecidableEq α] (n : ℕ) : SetOrbits (traceAction G T.carrier) T.carrier n → SetOrbits G α n :=
  Quotient.map (Set.powersetCard.map n (Function.Embedding.subtype (·∈T.carrier))) (by
    rintro a b ⟨h,hh⟩; obtain ⟨g,hg⟩ := h.property
    refine ⟨g,(set_transport_iff G g _ _).mpr ?_⟩
    intro x hx; obtain ⟨y,hy,rfl⟩ := (Set.powersetCard.mem_map_iff_mem_range ..).mp hx
    exact (Set.powersetCard.mem_map_iff_mem_range ..).mpr ⟨h.val y,(set_transport_iff _ h b a).mp hh y hy,hg y⟩)

private def forgetQ {γ : Type*} [DecidableEq γ] (K : Subgroup (Equiv.Perm γ)) (n : ℕ) : TupleOrbits K γ n → SetOrbits K γ n :=
  Quotient.map (Set.powersetCard.mulActionHom_of_embedding K γ n) (by
    rintro a b ⟨g,hg⟩; let f := Set.powersetCard.mulActionHom_of_embedding K γ n
    exact ⟨g,(map_smul f g b).symm.trans (congrArg f hg)⟩)

/-- The same subgroup, not a separately chosen countable structure, preserves every
unlabelled orbit count. Labellings are used only to choose a finite transporter. -/
noncomputable def setEquiv [DecidableEq α] (n : ℕ) : SetOrbits (traceAction G T.carrier) T.carrier n ≃ SetOrbits G α n := by
  classical
  let K := traceAction G T.carrier
  let e := Function.Embedding.subtype (·∈T.carrier)
  let up := Set.powersetCard.map n e
  let F := Set.powersetCard.mulActionHom_of_embedding G α n
  let F' := Set.powersetCard.mulActionHom_of_embedding K T.carrier n
  have square (v : Fin n↪T.carrier) : up (F' v) = F (v.trans e) := by
    apply Set.powersetCard.eq_iff_subset.mpr
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (Set.powersetCard.mem_map_iff_mem_range ..).mp hx
    obtain ⟨i,rfl⟩ := (Set.powersetCard.mem_ofFinEmb_iff_mem_range n _ v y).mp hy
    exact (Set.powersetCard.mem_ofFinEmb_iff_mem_range n _ _ _).mpr ⟨i,rfl⟩
  apply Equiv.ofBijective (T.traceSetMap n)
  constructor
  · intro u v
    induction u using Quotient.inductionOn with
    | _ a =>
      induction v using Quotient.inductionOn with
      | _ b =>
        intro eq
        obtain ⟨g,mv⟩ := Quotient.exact eq
        have inside := (set_transport_iff G g (up b) (up a)).mp mv
        obtain ⟨u,hu⟩ := Set.powersetCard.mulActionHom_of_embedding_surjective K T.carrier b
        have memu (i) : u i∈b := hu ▸ (Set.powersetCard.mem_ofFinEmb_iff_mem_range n _ _ _).mpr ⟨i,rfl⟩
        have target (i) : ∃q:T.carrier,q∈a ∧ q.val=g.val (u i).val :=
          (Set.powersetCard.mem_map_iff_mem_range ..).mp (inside (u i).val ((Set.powersetCard.mem_map_iff_mem_range ..).mpr ⟨u i,memu i,rfl⟩))
        choose q qa hq using target
        obtain ⟨h,hm⟩ := T.local_move u q ⟨g,fun i=>(hq i).symm⟩
        refine Quotient.sound ⟨h,(set_transport_iff K h b a).mpr ?_⟩
        intro x hx
        rw [←hu] at hx
        obtain ⟨i,rfl⟩ := (Set.powersetCard.mem_ofFinEmb_iff_mem_range ..).mp hx
        rw [hm]; exact qa i
  · intro o
    obtain ⟨v,hv⟩ := Set.powersetCard.mulActionHom_of_embedding_surjective G α o.out
    obtain ⟨u,eq⟩ := (T.tupleEquiv n).surjective (Quotient.mk _ v)
    have tuples : Quotient.mk (MulAction.orbitRel G (Fin n ↪ α)) (u.out.trans e) = Quotient.mk _ v :=
      (congrArg (T.traceTupleMap n) u.out_eq).trans eq
    exact ⟨Quotient.mk _ (F' u.out), (congrArg (Quotient.mk _) (square u.out)).trans ((congrArg (forgetQ G n) tuples).trans ((congrArg (Quotient.mk _) hv).trans o.out_eq))⟩

end OrbitTrace

/-- The arbitrary-degree and countable-degree Cameron problems have literally the same
finite inventories; no countability hypothesis is silently imposed on the original group. -/
theorem countable_model_orbit_counts [Infinite α] [DecidableEq α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) :
    ∃ (D : Set α), D.Countable ∧ D.Infinite ∧ ∃K : Subgroup (Equiv.Perm D),
      (∀n,Finite (TupleOrbits K D n)) ∧ ∀n,
      Nat.card (TupleOrbits K D n)=Nat.card (TupleOrbits G α n) ∧ Nat.card (SetOrbits K D n)=Nat.card (SetOrbits G α n) := by
  obtain ⟨T⟩ := exists_countable_orbit_trace G oligo
  let : ∀n,Finite (TupleOrbits G α n) := oligo
  exact ⟨T.carrier,T.countable,T.infinite,traceAction G T.carrier,fun n=>Finite.of_injective _ (T.tupleEquiv n).injective,
    fun n=>⟨Nat.card_congr (T.tupleEquiv n),Nat.card_congr (T.setEquiv n)⟩⟩

#print axioms exists_countable_orbit_trace
#print axioms OrbitTrace.tupleEquiv
#print axioms OrbitTrace.setEquiv
#print axioms countable_model_orbit_counts
end KiwiLean.R418
