# R418: countable orbit-equivalent reduction and binary shattering obstruction

Strict intermediate results for R418. These do not assert either complete Cameron root limit. Restore each fenced source to the indicated `formalization/`-relative path with its final newline. The logs are produced by Lean v4.35.0 using `-j1 -DwarningAsError=true --error=hasSorry` and record the exact `.lean` and `.olean` SHA-256. The given files use the existing pinned project imports.

## `KiwiLean/R418/CountableTrace.lean`

```lean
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
```

### Strict receipt

```text
START=2026-12-23T02:12:11Z
b32ba4098cc21646f7bde100ab5a9e2f8b744f8598d1491c9086305e771b4089  KiwiLean/R418/CountableTrace.lean
'KiwiLean.R418.exists_countable_orbit_trace' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.OrbitTrace.tupleEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.OrbitTrace.setEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.countable_model_orbit_counts' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:12:15Z
b32ba4098cc21646f7bde100ab5a9e2f8b744f8598d1491c9086305e771b4089  KiwiLean/R418/CountableTrace.lean
3732f1c9f1c7805b24e5ac72a7172a69a7f4093ac32247024b1990d69501c40a  .lake/build/lib/lean/KiwiLean/R418/CountableTrace.olean
```

## `KiwiLean/R418/BinaryShattering.lean`

```lean
import KiwiLean.R418.HiddenOrderGrowth
import Mathlib.Analysis.SpecificLimits.Normed

/-! A direct finite shattering obstruction in the canonical orbit structure. It applies
with tuple variables on both sides, parameters, and arbitrary collisions. Two-dimensional
binary tables alone already force the factorial-normalized *full lower* rate to infinity. -/
namespace KiwiLean.R418
open Filter FirstOrder FirstOrder.Language
open scoped NNReal ENNReal
variable {α : Type*}

private theorem scaled_polynomial_lt_two_pow (C p : ℕ) : ∀ᶠ m : ℕ in atTop,(C*m)^p < 2^m := by
  have conv := (summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) p (by norm_num : ‖(1/2:ℝ)‖<1)).mul_left ((C:ℝ)^p)
  filter_upwards [conv.tendsto_atTop_zero.eventually_lt_const (show (0:ℝ)<1 by norm_num)] with m hm
  have val : (((C:ℝ)*m)^p)/(2:ℝ)^m<1 := by
    simpa only [one_div,inv_pow,div_eq_mul_inv,mul_pow,mul_assoc,Pi.mul_apply,one_pow,one_mul] using hm
  exact_mod_cast (div_lt_one (show (0:ℝ)<2^m by positivity)).mp val

theorem factorial_escape_of_binary_tables (F : ℕ → ℕ) {d : ℕ} (width : 0 < d)
    (mono : Monotone F) (bound : ∀ m : ℕ, (2^m)^m ≤ F (m*d) * (m*d)^(m*d)) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, n.factorial*c^n < F n := by
  let C := (2*d)*(c+1)
  let p := 4*d
  obtain ⟨T,threshold⟩ := eventually_atTop.mp (scaled_polynomial_lt_two_pow C p)
  filter_upwards [eventually_ge_atTop ((T+1)*d)] with n hn
  let m := n/d
  let q := m*d
  have hT : T+1 ≤ m := (Nat.le_div_iff_mul_le width).2 hn
  have hm : 0 < m := by omega
  have hq : q ≤ n := Nat.div_mul_le_self n d
  have hpos : 0 < q := Nat.mul_pos hm width
  have hn' : 0 < n := hpos.trans_le hq
  have len : n ≤ 2*q := by
    have H : d*m+n%d=n := Nat.div_add_mod n d
    have He : q+n%d=n := by simpa only [q,Nat.mul_comm d m] using H
    have hdq : d ≤ q := Nat.le_mul_of_pos_left _ hm
    have hr := Nat.mod_lt n width
    omega
  have scaled : n*(c+1) ≤ C*m := calc
    n*(c+1) ≤ (2*q)*(c+1) := Nat.mul_le_mul_right _ len
    _ = C*m := by dsimp [C,q]; ring
  have nbase : n ≤ C*m := (Nat.le_mul_of_pos_right _ (Nat.succ_pos c)).trans scaled
  have ncbase : n*c ≤ C*m := (Nat.mul_le_mul_left n (Nat.le_succ c)).trans scaled
  have powSize : 2*n ≤ p*m := (Nat.mul_le_mul_left 2 len).trans_eq (by dsimp [p,q]; ring)
  have posBase : 0 < C*m := hn'.trans_le nbase
  by_contra! small
  have hi := (mono hq).trans small
  have hqq : q^q ≤ n^n := (Nat.pow_le_pow_left hq q).trans (Nat.pow_le_pow_right hn' hq)
  have contradiction : (2^m)^m ≤ (C*m)^(p*m) := calc
    (2^m)^m ≤ F q*q^q := bound m
    _ ≤ (n.factorial*c^n)*n^n := Nat.mul_le_mul hi hqq
    _ ≤ (n*c)^n*n^n := by
      rw [mul_pow]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ n.factorial_le_pow)
    _ ≤ (C*m)^n*(C*m)^n := Nat.mul_le_mul (Nat.pow_le_pow_left ncbase n) (Nat.pow_le_pow_left nbase n)
    _ = (C*m)^(2*n) := by rw [two_mul,pow_add]
    _ ≤ (C*m)^(p*m) := Nat.pow_le_pow_right posBase powSize
  have H := Nat.pow_lt_pow_left (threshold m (show T ≤ m by omega)) hm.ne'
  rw [←pow_mul] at H
  exact contradiction.not_gt H


/-- The uniform shattering property for a formula on two finite real tuple sorts
and a finite named real parameter tuple, evaluated in the actual structure. -/
def ShatteredInAction (G : Subgroup (Equiv.Perm α)) {p a b : ℕ}
    (φ : (actionLanguage G).Formula (Fin p ⊕ Fin a ⊕ Fin b)) : Prop :=
  ∀m : ℕ, ∃(s : Fin p→α) (y : Fin m→Fin b→α), ∀bits : Fin m→Bool,∃x : Fin a→α,
      ∀j, φ.Realize (Sum.elim s (Sum.elim x (y j))) ↔ bits j=true

/-- Parameter and coordinate collisions cost at most q^q, rather than invalidating the
injection, since the finite table is encoded in an actual injective q-tuple plus slot addresses. -/
theorem binary_table_bound [Infinite α] (G : Subgroup (Equiv.Perm α)) {p a b : ℕ}
    (φ : (actionLanguage G).Formula (Fin p ⊕ Fin a ⊕ Fin b)) (sh : ShatteredInAction G φ)
    (m : ℕ) (d : ℕ) (hd : d=1+p+a+b) [Finite (TupleOrbits G α (m*d))] :
    (2^m)^m ≤ Nat.card (TupleOrbits G α (m*d))*(m*d)^(m*d) := by
  classical
  let W := Fin m→Fin m→Bool
  obtain ⟨s,y,rows⟩ := sh m
  choose x hit using rows
  let z : α := Classical.arbitrary _
  let slots := Fin m × (Unit ⊕ Fin p ⊕ Fin a ⊕ Fin b)
  let pack (w : W) (slot : slots) : α := Sum.elim (fun _=>z) (Sum.elim s (Sum.elim (x (w slot.1)) (y slot.1))) slot.2
  have len : Fintype.card slots=m*d := by simp [slots,hd,Nat.add_assoc]
  have apart (u v : W) (g : G) (move : ∀t,g • pack u t=pack v t) : u=v := by
    funext i j
    let Vu := Sum.elim s (Sum.elim (x (u i)) (y j)); let Vv := Sum.elim s (Sum.elim (x (v i)) (y j))
    have aligned : (actionLanguageEquiv G g) ∘ Vu=Vv := by
      funext t; rcases t with k|k|k
      · exact move (i,.inr (.inl k))
      · exact move (i,.inr (.inr (.inl k)))
      · exact move (j,.inr (.inr (.inr k)))
    have eq := StrongHomClass.realize_formula (actionLanguageEquiv G g) φ (v:=Vu)
    rw [aligned] at eq
    have hb : u i j=true ↔ v i j=true := (hit (u i) j).symm.trans (eq.symm.trans (hit (v i) j))
    exact Bool.eq_iff_iff.mpr hb
  have H := repeated_tuple_key_bound (G:=G) len pack apart
  simpa only [W,Nat.card_eq_fintype_card (α:=Fin m→Fin m→Bool),Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] using H

/-- Macpherson-style shattering implication specialized to the exact orbit-growth
normalization: finite liminf already excludes any IP formula of fixed tuple widths. -/
theorem shattering_liminf_top [Infinite α] (G : Subgroup (Equiv.Perm α))
    (oligo : ∀n,Finite (TupleOrbits G α n)) {p a b : ℕ} (φ : (actionLanguage G).Formula (Fin p ⊕ Fin a ⊕ Fin b))
    (sh : ShatteredInAction G φ) : liminf (rootRate (tupleOrbitSeq G α)) atTop=⊤ := by
  let F (n : ℕ) := Nat.card (TupleOrbits G α n)
  let d := 1+p+a+b
  have width : 0<d := by dsimp [d]; omega
  have raw (m : ℕ) : (2^m)^m ≤ F (m*d)*(m*d)^(m*d) := by
    let : Finite (TupleOrbits G α (m*d)) := oligo _
    exact binary_table_bound G φ sh m d rfl
  by_contra finite
  let A := (liminf (rootRate (tupleOrbitSeq G α)) atTop).toNNReal
  let r := A+1
  have hr : liminf (rootRate (tupleOrbitSeq G α)) atTop < (r : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal finite,ENNReal.coe_lt_coe]
    exact lt_add_one A
  obtain ⟨c,hc⟩ := exists_nat_ge (r:ℝ)
  have grows := factorial_escape_of_binary_tables F width (labelled_orbits_mono oligo) raw c
  obtain ⟨n,hs,hg⟩ := ((frequently_le_pow_of_root_liminf_lt (tupleOrbitSeq G α) r hr).and_eventually grows).exists
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have ll : (F n:ℝ) / (n.factorial:ℝ) ≤ (c:ℝ)^n := by
    exact (show (F n:ℝ) / (n.factorial:ℝ) ≤ (r:ℝ)^n by simpa only [F,tupleOrbitSeq,NNReal.coe_div,NNReal.coe_natCast] using hs).trans
      (pow_le_pow_left₀ r.2 hc _)
  have L := (div_le_iff₀ hf).mp ll
  have R : (n.factorial:ℝ)*(c:ℝ)^n < (F n:ℝ) := by exact_mod_cast hg
  exact (not_lt_of_ge (by simpa only [mul_comm] using L)) R

#print axioms binary_table_bound
#print axioms shattering_liminf_top
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:12:22Z
5883a4a7d317416cc5a67f53ab8c523e7e6f9731537213d30003ae843dfb9744  KiwiLean/R418/BinaryShattering.lean
'KiwiLean.R418.binary_table_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.shattering_liminf_top' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:12:27Z
5883a4a7d317416cc5a67f53ab8c523e7e6f9731537213d30003ae843dfb9744  KiwiLean/R418/BinaryShattering.lean
2d981400bf1656e438069ecb49fb1580b1003d8c9582981789fc8d514f22235f  .lake/build/lib/lean/KiwiLean/R418/BinaryShattering.olean
```

## Manifest

```json
[
  {
    "path": "KiwiLean/R418/CountableTrace.lean",
    "source_sha256": "b32ba4098cc21646f7bde100ab5a9e2f8b744f8598d1491c9086305e771b4089",
    "olean_sha256": "3732f1c9f1c7805b24e5ac72a7172a69a7f4093ac32247024b1990d69501c40a",
    "axioms": {
      "KiwiLean.R418.exists_countable_orbit_trace": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.OrbitTrace.tupleEquiv": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.OrbitTrace.setEquiv": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.countable_model_orbit_counts": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/BinaryShattering.lean",
    "source_sha256": "5883a4a7d317416cc5a67f53ab8c523e7e6f9731537213d30003ae843dfb9744",
    "olean_sha256": "2d981400bf1656e438069ecb49fb1580b1003d8c9582981789fc8d514f22235f",
    "axioms": {
      "KiwiLean.R418.binary_table_bound": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.shattering_liminf_top": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  }
]
```

