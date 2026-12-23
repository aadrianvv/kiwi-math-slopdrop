# R418: true labelled partition EGF and finite-colour amplification giving the exact cellular tuple root 0

Strict intermediate results for R418. These do not assert either complete Cameron root limit. Restore each fenced source to the indicated `formalization/`-relative path with its final newline. The logs are produced by Lean v4.35.0 using `-j1 -DwarningAsError=true --error=hasSorry` and record the exact `.lean` and `.olean` SHA-256. The given files use the existing pinned project imports.

## `KiwiLean/R418/LabelledAssemblyEndpoint.lean`

```lean
import KiwiLean.R418.OccupancySeries
import KiwiLean.R418.NormalizedOrbitBounds
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Algebra.BigOperators.Field

/-! Final labelled amplification in §7: an actual component projection,
local finite-exterior palettes, and an entire quotient orbit EGF give
convergence for the original tuple orbit EGF at every common local
radius. This is not a hypothesis on growth or a presumed coefficient
inequality for the original group. -/
namespace KiwiLean.R418
open Filter Finset
open scoped NNReal ENNReal Topology
variable {α β : Type*}

theorem assembled_labelled_series (G : Subgroup (Equiv.Perm α)) (π : α→β) (ρ : G →* Equiv.Perm β)
    (commute : ∀ (g : G) x, π (g.val x)=ρ g (π x))
    (oligo : ∀ n : ℕ, Finite (TupleOrbits G α n)) (quotFin : ∀ k : ℕ, Finite (TupleOrbits ρ.range β k))
    (u : ℕ → ℕ) (palette : ∀ (c : β) m, ∃ col : PatchTuples {x | π x=c} m → Fin (u m),
      ∀ x y, col x=col y → ExteriorTupleTypeEq G {x | π x=c} x.val y.val)
    (entire : ∀ r : ℝ≥0, Summable (fun k : ℕ => tupleOrbitSeq ρ.range β k*r^k))
    (z : ℝ≥0) (localSum : Summable (fun j : ℕ => (u j:ℝ≥0)*z^j/(j.factorial:ℝ≥0))) :
    Summable (fun n : ℕ=>tupleOrbitSeq G α n*z^n) := by
  classical
  let : ∀n,Finite (TupleOrbits G α n) := oligo
  let : ∀k,Finite (TupleOrbits ρ.range β k) := quotFin
  let b (j : ℕ) : ℝ≥0 := (u j:ℝ≥0)*z^j/j.factorial
  let E (n k : ℕ) : ℝ≥0 := (Nat.card (OccupancyStratum G π n k):ℝ≥0)*z^n/n.factorial
  let Q := tupleOrbitSeq ρ.range β
  have pf (n : ℕ) : (0:ℝ≥0)<n.factorial := by exact_mod_cast n.factorial_pos
  have localTerm (j : ℕ) : (j.factorial:ℝ≥0)*b j=(u j:ℝ≥0)*z^j := by
    dsimp only [b]; field_simp [(pf j).ne']
  have mass {n k : ℕ} (f : Fin n→Fin k) : packedMass b ⟨n,f⟩=(∏i,(u (occupancyFiberSize f i):ℝ≥0))*z^n/n.factorial := by
    dsimp only [packedMass]
    simp_rw [localTerm]
    rw [prod_mul_distrib,Finset.prod_pow_eq_pow_sum,occupancy_sizes_sum]
  have coarse (n k : ℕ) : E n k ≤ Q k * ∑ f : Fin n→Fin k,packedMass b ⟨n,f⟩ := by
    have natB := labelled_partition_count G π ρ commute u palette n k
    let a : ℝ≥0 := Nat.card (OccupancyStratum G π n k)
    let q : ℝ≥0 := Nat.card (TupleOrbits ρ.range β k)
    let w : ℝ≥0 := ∑ f : Fin n→Fin k, ∏ i,(u (occupancyFiberSize f i):ℝ≥0)
    have bound : a*(k.factorial:ℝ≥0)≤q*w := by dsimp only [a,q,w]; exact_mod_cast natB
    simp_rw [mass]
    rw [←sum_div,←sum_mul]
    change a*z^n/n.factorial≤(q/k.factorial)*(w*z^n/n.factorial)
    have rw' : (q/k.factorial)*(w*z^n/n.factorial) = (q*w/k.factorial)*z^n/n.factorial := by ring
    rw [rw']
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ((le_div_iff₀ (pf k)).mpr bound) (by positivity)) (by positivity)
  have total (n : ℕ) : tupleOrbitSeq G α n*z^n=∑j : Fin (n+1),E n j.val := by
    dsimp only [E,tupleOrbitSeq]
    rw [←sum_div,←sum_mul,←Nat.cast_sum,←tuple_orbits_sum_strata G π n]
    ring
  have outer (n : ℕ) : ((tupleOrbitSeq G α n*z^n:ℝ≥0):ℝ≥0∞) ≤ ∑' k : ℕ, (Q k:ℝ≥0∞) * ∑' f : Fin n→Fin k,(packedMass b ⟨n,f⟩:ℝ≥0∞) := by
    rw [total,ENNReal.ofNNReal_finsetSum]
    calc (∑j : Fin (n+1),(E n j.val:ℝ≥0∞)) ≤ ∑' k : ℕ,(E n k:ℝ≥0∞) := by
           simpa only [tsum_fintype] using (ENNReal.tsum_comp_le_tsum_of_injective (Fin.val_injective (n:=n+1)) (fun k=>(E n k : ℝ≥0∞)))
         _ ≤ _ := ENNReal.tsum_le_tsum (fun k=>by
             simpa only [tsum_fintype,ENNReal.coe_mul,ENNReal.ofNNReal_finsetSum] using ENNReal.coe_le_coe.mpr (coarse n k))
  have bound : (∑' n : ℕ,((tupleOrbitSeq G α n*z^n:ℝ≥0):ℝ≥0∞)) ≤ ∑' k : ℕ,(Q k:ℝ≥0∞)*(∑'j,(b j:ℝ≥0∞))^k := by
    refine (ENNReal.tsum_le_tsum outer).trans ?_
    rw [ENNReal.tsum_comm]
    apply ENNReal.tsum_le_tsum
    intro k
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (by rw [←ENNReal.tsum_sigma]; exact packed_mass_upper b k) _
  apply ENNReal.tsum_coe_ne_top_iff_summable.mp
  apply ne_top_of_le_ne_top _ bound
  rw [←ENNReal.coe_tsum localSum]
  simpa only [ENNReal.coe_pow,ENNReal.coe_mul] using ENNReal.tsum_coe_ne_top_iff_summable.mpr (entire (∑'j,b j))

#print axioms assembled_labelled_series
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:25:57Z
f6b8256a96dfee433909bdc0f77fd95f45ece321c821e1a9cdc99bf31299b587  KiwiLean/R418/LabelledAssemblyEndpoint.lean
'KiwiLean.R418.assembled_labelled_series' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:26:01Z
f6b8256a96dfee433909bdc0f77fd95f45ece321c821e1a9cdc99bf31299b587  KiwiLean/R418/LabelledAssemblyEndpoint.lean
af8924d1e43ac26fd3460b399c29a73be0e3c2b03f1f19ef3215784c093e51da  .lake/build/lib/lean/KiwiLean/R418/LabelledAssemblyEndpoint.olean
```

## `KiwiLean/R418/ColourAmplification.lean`

```lean
import KiwiLean.R418.CellularDecorationSeries
import KiwiLean.R418.NormalizedOrbitBounds
import Mathlib.Data.Fintype.Perm

/-! From subexponential ordinary profiles of *all finite colourings* to the entire labelled
series, for genuine permutation groups. The inequality is `Fₙ kⁿ ≤ n! Aₙ(k)`: one finite
ordering of the edges suffices to recover the tuple orbit and its ordered colour string.
This avoids any labelled species or wreath-product algebra in the cellular corollary. -/
namespace KiwiLean.R418
open Finset
open scoped NNReal
universe u
variable {α : Type u}

namespace ColourAmplification
abbrev Rank (G : Subgroup (Equiv.Perm α)) (k n : ℕ) :=
  {q : DecorationGraph.Orbits G (Fin k) // DecorationGraph.orbitWt G (fun _=>1) q=n}

/-- The extra ordering accounts for at most `n!`, not `nⁿ`. All kⁿ ordered
colour assignments are distinguished even when the underlying tuple has automorphisms. -/
theorem read_coloured_order (G : Subgroup (Equiv.Perm α)) (n k : ℕ) :
    Nonempty ((TupleOrbits G α n × (Fin n→Fin k)) ↪ (Rank G k n × Equiv.Perm (Fin n))) := by
  classical
  let X := TupleOrbits G α n × (Fin n→Fin k)
  let label (x : X) : Fin n ↪ α×Fin k := ⟨fun i=>(x.1.out i,x.2 i),fun _ _ h=>x.1.out.injective (congrArg Prod.fst h)⟩
  let graph (x : X) : DecorationGraph α (Fin k) := ⟨univ.map (label x)⟩
  let q (x : X) : Rank G k n := ⟨Quotient.mk _ (graph x),by
    change (∑ _p∈univ.map (label x),1)=n
    simp⟩
  have align (x : X) : ∃h : G, h • graph x=(q x).val.out := Quotient.exact
    (show Quotient.mk (MulAction.orbitRel G _) (q x).val.out=Quotient.mk _ (graph x) from (q x).val.out_eq)
  choose a ha using align
  let addr (t : Rank G k n) := t.val.out.graph.equivFinOfCardEq (show t.val.out.graph.card=n by
    have H := (DecorationGraph.wt_out G (fun _ : Fin k=>1) t.val).trans t.property
    simpa [DecorationGraph.wt] using H)
  let transformed (x : X) (i : Fin n) : α×Fin k := ((a x).val (x.1.out i),x.2 i)
  have mem (x : X) (i) : transformed x i∈(q x).val.out.graph := by
    have H := (DecorationGraph.change_ext (a x).val (graph x) (q x).val.out).mp (ha x) (x.1.out i) (x.2 i)
    exact H.mp (mem_map_of_mem (label x) (mem_univ i))
  let code (x : X) (i) := addr (q x) ⟨transformed x i,mem x i⟩
  have inject (x : X) : Function.Injective (code x) := by
    intro i j h
    have pair := congrArg Subtype.val ((addr (q x)).injective h)
    exact x.1.out.injective ((a x).val.injective (congrArg Prod.fst pair))
  let e (x : X) := Equiv.ofBijective (code x) ⟨inject x,Finite.surjective_of_injective (inject x)⟩
  let read (t : Rank G k n) (i : Fin n) := ((addr t).symm i).val
  have atI (x : X) (i) : read (q x) (e x i)=transformed x i := congrArg Subtype.val ((addr (q x)).symm_apply_apply _)
  refine ⟨⟨fun x=>(q x,e x),?_⟩⟩
  intro x y he
  have equivalent (i) : transformed x i=transformed y i := (atI x i).symm.trans
    ((congrArg (fun t : Rank G k n × Equiv.Perm (Fin n)=>read t.1 (t.2 i)) he).trans (atI y i))
  refine Prod.ext ?_ (funext fun i=>congrArg Prod.snd (equivalent i))
  let g : G := (a y)⁻¹*(a x)
  have move : g • x.1.out=y.1.out := Function.Embedding.ext (fun i=>
    (congrArg (a y).val.symm (congrArg Prod.fst (equivalent i))).trans ((a y).val.symm_apply_apply _))
  calc x.1 = Quotient.mk _ x.1.out := x.1.out_eq.symm
       _ = Quotient.mk _ y.1.out := (Quotient.sound (show MulAction.orbitRel G _ y.1.out x.1.out from ⟨g,move⟩)).symm
       _ = y.1 := y.1.out_eq

/-- Finiteness of the actual finite-colour levels uses only the genuine generating class. -/
theorem finite_rank {G : Subgroup (Equiv.Perm α)} (C : CellularGenerated G) (k n : ℕ) : Finite (Rank G k n) := by
  have s := DecorationGraph.cellular_series C (fun _ : Fin k=>1) (fun _=>by decide)
    (z:=1/2) (by norm_num) (by norm_num) Summable.of_finite
  apply Finite.of_summable_const (pow_pos (by norm_num : (0:ℝ)<1/2) n)
  exact (s.comp_injective (Subtype.val_injective : Function.Injective (Subtype.val : Rank G k n→_))).congr
    (fun t=>congrArg ((1/2:ℝ)^·) t.property)

theorem rank_series {G : Subgroup (Equiv.Perm α)} (C : CellularGenerated G) (k : ℕ) (r : ℝ)
    (hr : 0≤r) (low : r<1) : Summable (fun n : ℕ=>(Nat.card (Rank G k n):ℝ)*r^n) := by
  classical
  have s := DecorationGraph.cellular_series C (fun _ : Fin k=>1) (fun _=>by decide) hr low Summable.of_finite
  let ar := DecorationGraph.orbitWt G (fun _ : Fin k=>1)
  let unlink : ((n:ℕ)×Rank G k n) ≃ DecorationGraph.Orbits G (Fin k) := Equiv.sigmaFiberEquiv ar
  have ser : Summable (fun t : (n:ℕ)×Rank G k n=>r^t.1) := (s.comp_injective unlink.injective).congr
    (fun t=>congrArg (r^·) t.2.property)
  have h := ((summable_sigma_of_nonneg (f:=fun t : (n:ℕ)×Rank G k n=>r^t.1) (fun t=>pow_nonneg hr _)).mp ser).2
  apply h.congr
  intro n
  let : Finite (Rank G k n) := finite_rank C k n
  let : Fintype (Rank G k n) := Fintype.ofFinite _
  simp [tsum_fintype,Nat.card_eq_fintype_card,nsmul_eq_mul]

/-- For every radius choose an integer k larger than it, and dominate the actual factorial-
normalized tuple EGF at z by the ordinary k-colour series at z/k. -/
theorem cellular_entire_by_colours {G : Subgroup (Equiv.Perm α)} (C : CellularGenerated G) :
    (∀n,Finite (TupleOrbits G α n)) ∧ ∀z:ℝ≥0,Summable (fun n : ℕ=>tupleOrbitSeq G α n*z^n) := by
  classical
  let : ∀k n,Finite (Rank G k n) := finite_rank C
  have fin (n : ℕ) : Finite (TupleOrbits G α n) := by
    let e := (read_coloured_order G n 1).some
    exact Finite.of_injective (fun t : TupleOrbits G α n=>e (t,fun _=>0)) (fun _ _ h=>congrArg Prod.fst (e.injective h))
  let : ∀n,Finite (TupleOrbits G α n) := fin
  refine ⟨fin,?_⟩
  intro z
  obtain ⟨k,hk⟩ := exists_nat_gt (z:ℝ)
  have kp : 0<(k:ℝ) := z.2.trans_lt hk
  let r := (z:ℝ)/k
  have low : r<1 := (div_lt_one kp).mpr hk
  have nonneg : 0≤r := div_nonneg z.2 kp.le
  have s := rank_series C k r nonneg low
  apply NNReal.summable_coe.mp
  apply Summable.of_nonneg_of_le (fun _=>NNReal.coe_nonneg _) _ s
  intro n
  let e := (read_coloured_order G n k).some
  have B := Nat.card_le_card_of_injective e e.injective
  have natB : Nat.card (TupleOrbits G α n)*k^n ≤ Nat.card (Rank G k n)*n.factorial := by
    simpa only [Nat.card_prod,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card (α:=Equiv.Perm (Fin n)),Fintype.card_perm,Fintype.card_fin] using B
  have bound : (Nat.card (TupleOrbits G α n):ℝ)*(k:ℝ)^n ≤ (Nat.card (Rank G k n):ℝ)*n.factorial := by exact_mod_cast natB
  have fac : 0<(n.factorial:ℝ) := by exact_mod_cast n.factorial_pos
  have scale : (z:ℝ)=k*r := by dsimp only [r]; field_simp
  simp only [tupleOrbitSeq,NNReal.coe_mul,NNReal.coe_div,NNReal.coe_pow,NNReal.coe_natCast]
  rw [scale,mul_pow,div_mul_eq_mul_div,←mul_assoc]
  apply (div_le_iff₀ fac).mpr
  calc (Nat.card (TupleOrbits G α n):ℝ)*(k:ℝ)^n*r^n ≤ (Nat.card (Rank G k n):ℝ)*n.factorial*r^n := mul_le_mul_of_nonneg_right bound (pow_nonneg nonneg _)
       _ = _ := by ring

#print axioms read_coloured_order
#print axioms cellular_entire_by_colours
end ColourAmplification
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:28:32Z
551d4f27fce7d849660a163a458f26e52bc4977dc4f52e12ef2bf3e39b807dd5  KiwiLean/R418/ColourAmplification.lean
'KiwiLean.R418.ColourAmplification.read_coloured_order' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.ColourAmplification.cellular_entire_by_colours' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
EXIT=0
END=2026-12-23T02:28:36Z
551d4f27fce7d849660a163a458f26e52bc4977dc4f52e12ef2bf3e39b807dd5  KiwiLean/R418/ColourAmplification.lean
72f28a64fb16ac927ec4a7dc4eb3dfcfb9b77f813cbe3056ba4716b412580b95  .lake/build/lib/lean/KiwiLean/R418/ColourAmplification.olean
```

## `KiwiLean/R418/CellularLabelled.lean`

```lean
import KiwiLean.R418.ColourAmplification

/-! Labelled analytic conclusion of BBH on the concrete cellular hierarchy. It follows
from genuine finite-colour amplification, not an assumed enumeration or classification. -/
namespace KiwiLean.R418
open Filter
open scoped NNReal ENNReal Topology
variable {α : Type*}

def EntireTupleAction (G : Subgroup (Equiv.Perm α)) : Prop :=
  (∀n,Finite (TupleOrbits G α n)) ∧ ∀ z : ℝ≥0, Summable (fun n : ℕ=>tupleOrbitSeq G α n*z^n)

theorem cellular_labelled_entire {G : Subgroup (Equiv.Perm α)} (C : CellularGenerated G) : EntireTupleAction G :=
  ColourAmplification.cellular_entire_by_colours C

/-- The factorial-normalized tuple limit is zero on every actual cellular group. -/
theorem cellular_tuple_root_limit {G : Subgroup (Equiv.Perm α)} (C : CellularGenerated G) :
    Tendsto (rootRate (tupleOrbitSeq G α)) atTop (𝓝 0) := by
  apply tendsto_of_le_liminf_of_limsup_le bot_le
  apply (limsup_le_iff).mpr
  intro b hb
  obtain ⟨r,hr,hb'⟩ := exists_between hb
  have rt : r≠⊤ := (hb'.trans_le le_top).ne
  have pos : 0<r.toNNReal := by rw [←ENNReal.coe_pos,ENNReal.coe_toNNReal rt]; exact hr
  have sum := (cellular_labelled_entire C).2 r.toNNReal⁻¹
  have s : Summable (fun n : ℕ=>tupleOrbitSeq G α n/r.toNNReal^n) := by simpa only [div_eq_mul_inv,inv_pow] using sum
  filter_upwards [eventually_root_le_of_summable pos s] with n hn
  exact hn.trans_lt (by rwa [ENNReal.coe_toNNReal rt])

#print axioms cellular_labelled_entire
#print axioms cellular_tuple_root_limit
end KiwiLean.R418
```

### Strict receipt

```text
START=2026-12-23T02:28:36Z
eac7314852f748849b60f713b6b8fbce0ab4459e044ab6c122f75e36f0ad2862  KiwiLean/R418/CellularLabelled.lean
'KiwiLean.R418.cellular_labelled_entire' depends on axioms: [propext, Classical.choice, Quot.sound]
'KiwiLean.R418.cellular_tuple_root_limit' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT=0
END=2026-12-23T02:28:39Z
eac7314852f748849b60f713b6b8fbce0ab4459e044ab6c122f75e36f0ad2862  KiwiLean/R418/CellularLabelled.lean
507ccfcc78cb970b244896741aeb5f5f9ad675b16e659d4a7696c1c6ee1fa382  .lake/build/lib/lean/KiwiLean/R418/CellularLabelled.olean
```

## Manifest

```json
[
  {
    "path": "KiwiLean/R418/LabelledAssemblyEndpoint.lean",
    "source_sha256": "f6b8256a96dfee433909bdc0f77fd95f45ece321c821e1a9cdc99bf31299b587",
    "olean_sha256": "af8924d1e43ac26fd3460b399c29a73be0e3c2b03f1f19ef3215784c093e51da",
    "axioms": {
      "KiwiLean.R418.assembled_labelled_series": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/ColourAmplification.lean",
    "source_sha256": "551d4f27fce7d849660a163a458f26e52bc4977dc4f52e12ef2bf3e39b807dd5",
    "olean_sha256": "72f28a64fb16ac927ec4a7dc4eb3dfcfb9b77f813cbe3056ba4716b412580b95",
    "axioms": {
      "KiwiLean.R418.ColourAmplification.read_coloured_order": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.ColourAmplification.cellular_entire_by_colours": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  },
  {
    "path": "KiwiLean/R418/CellularLabelled.lean",
    "source_sha256": "eac7314852f748849b60f713b6b8fbce0ab4459e044ab6c122f75e36f0ad2862",
    "olean_sha256": "507ccfcc78cb970b244896741aeb5f5f9ad675b16e659d4a7696c1c6ee1fa382",
    "axioms": {
      "KiwiLean.R418.cellular_labelled_entire": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ],
      "KiwiLean.R418.cellular_tuple_root_limit": [
        "propext",
        "Classical.choice",
        "Quot.sound"
      ]
    }
  }
]
```

