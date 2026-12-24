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
