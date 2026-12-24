# R418: sharp unlabelled set rate on bounded covers of cellular quotients

For any actual subgroup and equivariant partition into uniformly bounded finite fibres, with cellular closed quotient, original n-set orbit spaces are proved finite (not assumed); the ordinary series converges for every z<1 and the n-th root of the actual n-set orbit number tends to exactly one on infinite original degree. No equivariant choice of fibre names or untwisted deck action is assumed. The structurally cellular original-action corollary is the identity cover. The separate finite-partition theorem needs no G-invariant partition but does require the explicitly stated local exterior-colour bounds. No general Cameron limit or novelty relative to the literature is claimed.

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
      "module": "FinitePartitionSetSeries",
      "source_sha256": "9268e53006df1eafdf8c1ba61b201bd9e963c70a37305d5d496a8dbfe4826675",
      "object_sha256": "94f11e15c9728c210259f8a964ac65dfeacd5a0d5e5ef81fbd9e298de5400f45",
      "strict_log": "START=2026-12-23T02:35:07Z\n9268e53006df1eafdf8c1ba61b201bd9e963c70a37305d5d496a8dbfe4826675  KiwiLean/R418/FinitePartitionSetSeries.lean\n'KiwiLean.R418.finite_partition_set_series' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:35:12Z\n9268e53006df1eafdf8c1ba61b201bd9e963c70a37305d5d496a8dbfe4826675  KiwiLean/R418/FinitePartitionSetSeries.lean\n94f11e15c9728c210259f8a964ac65dfeacd5a0d5e5ef81fbd9e298de5400f45  .lake/build/lib/lean/KiwiLean/R418/FinitePartitionSetSeries.olean\n"
    },
    {
      "module": "FiniteCoverRate",
      "source_sha256": "2be70546c05372cd579f0178daeeb896d648412626298777078ebfa20d7a828d",
      "object_sha256": "7e7f1446f7df83957c87d866d9584fbbf77bcd8e3cbd0ca204dca69b7a11e59a",
      "strict_log": "START=2026-12-23T02:35:12Z\n2be70546c05372cd579f0178daeeb896d648412626298777078ebfa20d7a828d  KiwiLean/R418/FiniteCoverRate.lean\n'KiwiLean.R418.finite_cover_finite_sets' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.finite_cover_set_series' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.finite_cover_exact_set_rate' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:35:16Z\n2be70546c05372cd579f0178daeeb896d648412626298777078ebfa20d7a828d  KiwiLean/R418/FiniteCoverRate.lean\n7e7f1446f7df83957c87d866d9584fbbf77bcd8e3cbd0ca204dca69b7a11e59a  .lake/build/lib/lean/KiwiLean/R418/FiniteCoverRate.olean\n"
    },
    {
      "module": "CellularSetRate",
      "source_sha256": "078c2daf816c173e44302d32dbb4c308a58ebf641fcb1f158e610ba0b53647bd",
      "object_sha256": "ce209a6774cde56f26cfe226a0d6c1aa1e3501a65c20381c45b142565106e505",
      "strict_log": "START=2026-12-23T02:35:37Z\n078c2daf816c173e44302d32dbb4c308a58ebf641fcb1f158e610ba0b53647bd  KiwiLean/R418/CellularSetRate.lean\n'KiwiLean.R418.DecorationGraph.cellular_finite_set_orbits' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.DecorationGraph.cellular_set_series' depends on axioms: [propext, Classical.choice, Quot.sound]\n'KiwiLean.R418.DecorationGraph.cellular_set_root_limit' depends on axioms: [propext, Classical.choice, Quot.sound]\nEXIT=0\nEND=2026-12-23T02:35:40Z\n078c2daf816c173e44302d32dbb4c308a58ebf641fcb1f158e610ba0b53647bd  KiwiLean/R418/CellularSetRate.lean\nce209a6774cde56f26cfe226a0d6c1aa1e3501a65c20381c45b142565106e505  .lake/build/lib/lean/KiwiLean/R418/CellularSetRate.olean\n"
    }
  ]
}
```

## `KiwiLean/R418/FinitePartitionSetSeries.lean`

```lean
import KiwiLean.R418.Assembly
import KiwiLean.R418.NormalizedOrbitBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! A finite genuine component quotient does not need BBH or a
Burnside comparison. Ordering its finitely many components only costs a
fixed product of local ordinary series. The coding uses actual finite
exterior stabilizers (no global numbering invariance is assumed). -/
namespace KiwiLean.R418
open Finset
open scoped NNReal ENNReal Pointwise
variable {α β : Type*} [DecidableEq α]

private lemma tsum_coloured_words {Y : Type*} (b : Y→ℝ≥0∞) (q : ℕ) :
    (∑' t : Fin q→Y, ∏ i,b (t i))=(∑'j,b j)^q := by
  induction q with
  | zero => simp [tsum_fintype]
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k+1)=>Y)
    rw [←e.tsum_eq (fun t => ∏ i,b (t i)),ENNReal.tsum_prod']
    simp only [e,Fin.consEquiv_apply,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,ENNReal.tsum_mul_left,ih,ENNReal.tsum_mul_right,pow_succ']

private abbrev SetIn (π : α→β) (i : β) (n : ℕ) := {s : Set.powersetCard α n // ∀z∈s.val,π z=i}
private abbrev LocalTag (K : ℕ→ℕ) := (j : ℕ) × Fin (K j)

/-- An orbit of n-sets over a *fixed finite partition* can be charged
to one ordered list of actual component sizes and local colours. -/
theorem finite_partition_set_series (G : Subgroup (Equiv.Perm α)) {q : ℕ} (π : α→Fin q)
    (oligo : ∀n,Finite (SetOrbits G α n)) (K : ℕ→ℕ)
    (col : ∀(i : Fin q) (j : ℕ),SetIn π i j→Fin (K j))
    (detect : ∀i j s t,col i j s=col i j t → ExteriorSetTypeEq G {x|π x=i} s.val.val t.val.val)
    (z : ℝ≥0) (localSum : Summable (fun j : ℕ=>(K j:ℝ≥0)*z^j)) :
    Summable (fun n : ℕ=>setOrbitSeq G α n*z^n) := by
  classical
  let piece (s : Finset α) (i : Fin q) := s.filter (fun x=>π x=i)
  let part (s : Finset α) (i : Fin q) : SetIn π i (piece s i).card :=
    ⟨⟨piece s i,rfl⟩,fun _ hz=>(mem_filter.mp hz).2⟩
  let O := (n : ℕ) × SetOrbits G α n
  let word (o : O) (i : Fin q) : LocalTag K := ⟨(piece o.2.out.val i).card,col i _ (part o.2.out.val i)⟩
  have weight (o : O) : (∑i,(word o i).1)=o.1 :=
    (card_eq_sum_card_fiberwise (s:=o.2.out.val) (t:=univ) (f:=π) (fun _ _=>mem_univ _)).symm.trans o.2.out.property
  have unpack (i : Fin q) {n k : ℕ} (s : SetIn π i n) (t : SetIn π i k)
      (eq : (⟨n,col i n s⟩ : LocalTag K)=⟨k,col i k t⟩) : ExteriorSetTypeEq G {x |π x=i} s.val.val t.val.val := by
    obtain rfl : n=k := congrArg Sigma.fst eq
    exact detect i n s t (sigma_mk_injective (β:=fun k=>Fin (K k)) eq)
  have inj : Function.Injective word := by
    rintro ⟨n,o⟩ ⟨k,u⟩ eq
    obtain rfl : n=k := (weight ⟨n,o⟩).symm.trans ((congrArg (fun h : Fin q → LocalTag K => ∑i,(h i).1) eq).trans (weight ⟨k,u⟩))
    have he (i : Fin q) := unpack i (part o.out.val i) (part u.out.val i) (congrFun eq i)
    have dis (i j : Fin q) (ne : i≠j) : Disjoint ({x : α | π x=i} : Set α) ({x : α | π x=j} : Set α) := Set.disjoint_left.mpr fun _ hi hj=>ne (hi.symm.trans hj)
    obtain ⟨g,hg,move⟩ := assemble_set_types G (fun i=>{x|π x=i}) dis (piece o.out.val) (piece u.out.val)
      (fun i=>(part o.out.val i).property) (fun i=>(part u.out.val i).property) he
    let h : G := ⟨g,hg⟩
    have hu : h • o.out=u.out := by
      apply Subtype.ext
      ext a
      change a ∈ h • o.out.val ↔ a ∈ u.out.val
      rw [Finset.mem_smul_finset]
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact (mem_filter.mp ((move (π x) (g x)).mp ⟨x,mem_filter.mpr ⟨hx,rfl⟩,rfl⟩)).1
      · intro ha
        obtain ⟨x,hx,eq⟩ := (move (π a) a).mpr (mem_filter.mpr ⟨ha,rfl⟩)
        exact ⟨x,(mem_filter.mp hx).1,eq⟩
    apply congrArg (Sigma.mk n)
    calc o = Quotient.mk _ o.out := o.out_eq.symm
         _ = Quotient.mk _ u.out := Eq.symm (Quotient.sound ⟨h,hu⟩)
         _ = u := u.out_eq
  let b (t : LocalTag K) := (z:ℝ≥0∞)^t.1
  have eval (o : O) : (∏i,b (word o i))=(z:ℝ≥0∞)^o.1 := by
    simp only [b,Finset.prod_pow_eq_pow_sum,weight]
  have base : (∑' t,b t)=∑'j,((K j:ℝ≥0∞)*(z:ℝ≥0∞)^j) := by
    rw [ENNReal.tsum_sigma' b]
    apply tsum_congr
    intro j
    simp [b,tsum_fintype,nsmul_eq_mul]
  have rearrange : (∑' n : ℕ,((setOrbitSeq G α n*z^n:ℝ≥0):ℝ≥0∞)) = ∑'o : O,(z:ℝ≥0∞)^o.1 := by
    rw [ENNReal.tsum_sigma' (fun o : O=>(z:ℝ≥0∞)^o.1)]
    apply tsum_congr
    intro j
    let : Finite (SetOrbits G α j) := oligo j
    let : Fintype (SetOrbits G α j) := Fintype.ofFinite _
    simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,setOrbitSeq,Nat.card_eq_fintype_card,ENNReal.coe_mul,ENNReal.coe_natCast,ENNReal.coe_pow]
  apply ENNReal.tsum_coe_ne_top_iff_summable.mp
  rw [rearrange]
  have le : (∑' o : O,(z:ℝ≥0∞)^o.1)≤(∑'t,b t)^q := by
    rw [←tsum_coloured_words]
    simpa only [eval] using ENNReal.tsum_comp_le_tsum_of_injective inj (fun t : Fin q→LocalTag K=>∏i,b (t i))
  apply ne_top_of_le_ne_top _ le
  apply ENNReal.pow_ne_top
  rw [base]
  simpa only [ENNReal.coe_mul,ENNReal.coe_pow,ENNReal.coe_natCast] using ENNReal.tsum_coe_ne_top_iff_summable.mpr localSum

#print axioms finite_partition_set_series
end KiwiLean.R418
```

## `KiwiLean/R418/FiniteCoverRate.lean`

```lean
import KiwiLean.R418.UnlabelledAssemblyEndpoint
import KiwiLean.R418.OrbitAllowances
import Mathlib.Data.Fintype.Powerset

/-! Sharp unlabelled growth on bounded finite covers of cellular quotients.
The original action itself is not assumed cellular. The finite fibre identifications
are arbitrary, not compatible with any group element or with each other. -/
namespace KiwiLean.R418
open Filter OccupiedSetPattern
open scoped NNReal ENNReal Topology
variable {α β : Type*}

private noncomputable def subsetTag {G : Subgroup (Equiv.Perm α)} {C : Set α} {d : ℕ}
    (e : C ↪ Fin d) (j : ℕ) : ExteriorSetPalette G C j ↪ Set (Fin d) := by
  let S (v : LocalSets C j) := {a : C|a.val∈v.val.val}
  let key (v : ExteriorSetPalette G C j) : Set (Fin d) := e '' (S v.out)
  refine ⟨key,?_⟩
  intro a b h
  have H := (Set.image_injective.mpr e.injective) (show e '' (S a.out)=e '' (S b.out) from h)
  have changeSet (v w : LocalSets C j) (eq : S v=S w) : v=w := by
    apply Subtype.ext; apply Subtype.ext
    ext x; constructor
    · intro hx; have yes : (⟨x,v.property x hx⟩ : C)∈S v := hx
      exact (Set.ext_iff.mp eq _).mp yes
    · intro hx; have yes : (⟨x,w.property x hx⟩ : C)∈S w := hx
      exact (Set.ext_iff.mp eq _).mpr yes
  exact a.out_eq.symm.trans ((congrArg (Quotient.mk _) (changeSet _ _ H)).trans b.out_eq)

/-- Oligomorphy on finite sets is inherited by the cover, not an extra premise.
One positive-radius sum (z=1/2) controls all homogeneous levels of the true orbit embedding. -/
theorem finite_cover_finite_sets [DecidableEq α] (G : Subgroup (Equiv.Perm α)) (π : α→β)
    (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (d : ℕ) (bounded : ∀c,cells π c ↪ Fin d) (C : CellularGenerated (finiteAgreementClosure ρ.range)) (n : ℕ) :
    Finite (SetOrbits G α n) := by
  classical
  let k := Fintype.card (Set (Fin d))
  let K := fun _ : ℕ=>k
  let w (t : Tag K) := t.1+1
  let z : ℝ := 1/2
  have pos : 0<z := by norm_num [z]
  have small : z<1 := by norm_num [z]
  have gt := summable_geometric_of_lt_one pos.le small
  have sg : Summable (fun j : ℕ=>(k:ℝ)*z^(j+1)) := ((summable_nat_add_iff 1).mpr gt).mul_left _
  have tagged : Summable (fun t : Tag K=>z^(w t)) :=
    (summable_sigma_of_nonneg (f:=fun t : Tag K=>z^(w t)) (fun _=>pow_nonneg pos.le _)).mpr
      ⟨fun _=>Summable.of_finite,sg.congr (fun j=>by simp [w,K,tsum_fintype,nsmul_eq_mul])⟩
  have S := DecorationGraph.cellular_series C w (fun _=>Nat.succ_pos _) pos.le small tagged
  obtain ⟨E,wt⟩ := setOrbit_decoration_embedding G π ρ commute K
    (fun c j=>(subsetTag (G:=G) (bounded c) j).trans (Fintype.equivFin (Set (Fin d))).toEmbedding)
  let send (a : SetOrbits G α n) := E ⟨n,a⟩
  have inj : Function.Injective send := E.injective.comp (sigma_mk_injective (β:=fun j=>SetOrbits G α j) (i:=n))
  apply Finite.of_summable_const (pow_pos pos n)
  exact (S.comp_injective inj).congr (fun a=>congrArg (z^·) (wt ⟨n,a⟩))

/-- Unlabelled coefficients of the cover itself converge at every radius below one,
even with arbitrary twists between fibres and no independent local deck actions. -/
theorem finite_cover_set_series [DecidableEq α] (G : Subgroup (Equiv.Perm α)) (π : α→β)
    (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (d : ℕ) (bounded : ∀c,cells π c ↪ Fin d)
    (C : CellularGenerated (finiteAgreementClosure ρ.range)) (z : ℝ≥0) (hz : z<1) :
    Summable (fun n : ℕ=>setOrbitSeq G α n*z^n) := by
  classical
  let k := Fintype.card (Set (Fin d))
  apply partition_set_series_of_cellular G π ρ commute (finite_cover_finite_sets G π ρ commute d bounded C) (fun _=>k)
    (fun c j=>(subsetTag (G:=G) (bounded c) j).trans (Fintype.equivFin (Set (Fin d))).toEmbedding) C z hz
  apply NNReal.summable_coe.mp
  simpa using (summable_geometric_of_lt_one z.2 (show (z:ℝ)<1 from hz)).mul_left (k:ℝ)

/-- Sharp root exactly one for every infinite bounded finite cover of a
structurally cellular quotient, including non-labelled and twisted covers. -/
theorem finite_cover_exact_set_rate [Infinite α] [DecidableEq α] (G : Subgroup (Equiv.Perm α)) (π : α→β)
    (ρ : G→*Equiv.Perm β) (commute : ∀(g:G) x,π (g.val x)=ρ g (π x))
    (d : ℕ) (bounded : ∀c,cells π c ↪ Fin d)
    (C : CellularGenerated (finiteAgreementClosure ρ.range)) :
    Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 1) := by
  refine tendsto_of_le_liminf_of_limsup_le (actual_set_liminf_one_le G (finite_cover_finite_sets G π ρ commute d bounded C)) ((limsup_le_iff).mpr ?_)
  intro b hb
  obtain ⟨r,hr,hb'⟩ := exists_between hb
  have hrT : r≠⊤ := (hb'.trans_le le_top).ne
  have h : (1:ℝ≥0)<r.toNNReal := by rwa [←ENNReal.coe_lt_coe,ENNReal.coe_toNNReal hrT]
  have sum := finite_cover_set_series G π ρ commute d bounded C r.toNNReal⁻¹ (inv_lt_one_of_one_lt₀ h)
  have S : Summable (fun n : ℕ=>setOrbitSeq G α n/r.toNNReal^n) := by simpa only [div_eq_mul_inv,inv_pow] using sum
  filter_upwards [eventually_root_le_of_summable (zero_lt_one.trans h) S] with n hn
  exact hn.trans_lt (by rwa [ENNReal.coe_toNNReal hrT])

#print axioms finite_cover_finite_sets
#print axioms finite_cover_set_series
#print axioms finite_cover_exact_set_rate
end KiwiLean.R418
```

## `KiwiLean/R418/CellularSetRate.lean`

```lean
import KiwiLean.R418.FiniteCoverRate
/-! The exact ordinary rate for a structurally cellular action is the degree-one
case of the more general finite-cover theorem. Neither conclusion assumes oligomorphy. -/
namespace KiwiLean.R418.DecorationGraph
open Filter OccupiedSetPattern
open scoped NNReal ENNReal Topology
variable {α : Type*}

private def single (c : α) : cells id c ↪ Fin 1 :=
  ⟨fun _=>0,fun x y _=>Subtype.ext (x.property.trans y.property.symm)⟩

private theorem close {G : Subgroup (Equiv.Perm α)} (C : CellularGenerated G) :
    CellularGenerated (finiteAgreementClosure G.subtype.range) :=
  .supergroup (fun g hg=>le_finiteAgreementClosure _ ⟨(⟨g,hg⟩ : G),rfl⟩) C

theorem cellular_finite_set_orbits [DecidableEq α] {G : Subgroup (Equiv.Perm α)} (C : CellularGenerated G) (n : ℕ) :
    Finite (SetOrbits G α n) := finite_cover_finite_sets G id G.subtype (fun _ _=>rfl) 1 single (close C) n

theorem cellular_set_series [DecidableEq α] {G : Subgroup (Equiv.Perm α)} (C : CellularGenerated G)
    (z : ℝ≥0) (hz : z<1) : Summable (fun n : ℕ=>setOrbitSeq G α n*z^n) :=
  finite_cover_set_series G id G.subtype (fun _ _=>rfl) 1 single (close C) z hz

theorem cellular_set_root_limit [Infinite α] [DecidableEq α] {G : Subgroup (Equiv.Perm α)}
    (C : CellularGenerated G) : Tendsto (rootRate (setOrbitSeq G α)) atTop (𝓝 1) :=
  finite_cover_exact_set_rate G id G.subtype (fun _ _=>rfl) 1 single (close C)

#print axioms cellular_finite_set_orbits
#print axioms cellular_set_series
#print axioms cellular_set_root_limit
end KiwiLean.R418.DecorationGraph
```
