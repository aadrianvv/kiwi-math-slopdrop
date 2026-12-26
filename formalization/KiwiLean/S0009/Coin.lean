import KiwiLean.S0009.Word
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! A subprobability on the two letters induces multiplicative
weights on finite paths. The associated measure on *all* words need
not be finite. Concatenation is an exact product at a stopping line. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter MeasureTheory
open scoped Topology
open scoped ENNReal

scoped instance wordMeasurableSpace : MeasurableSpace Word := ⊤
scoped instance wordMeasurableSingleton : MeasurableSingletonClass Word :=
  ⟨fun _ => trivial⟩

lemma word_meas (A : Set Word) : MeasurableSet A := trivial

structure Coin where
  up : ℝ
  down : ℝ
  un : 0 ≤ up
  dn : 0 ≤ down
  total : up + down ≤ 1

def chain (A : Set Word) (B : Word → Set Word) : Set Word :=
  {w | ∃ u ∈ A, ∃ v ∈ B u, u++v=w}

def join (A B : Set Word) := chain A (fun _ => B)

lemma Stop.unique {A : Set Word} (h : Stop A) {u v w z : Word}
    (a : u ∈ A) (b : w ∈ A) (e : u++v = w++z) : u = w := by
  rcases List.append_eq_append_iff.mp e with ⟨t,t1,_⟩|⟨t,t1,_⟩
  · subst w
    rw [h _ _ a b,List.append_nil]
  subst u
  rw [h _ _ b a,List.append_nil]

lemma Stop.chain {A : Set Word} {B : Word → Set Word} (h : Stop A)
    (k : ∀ w ∈ A, Stop (B w)) : Stop (chain A B) := by
  rintro _ z ⟨u,hu,v,hv,rfl⟩ ⟨a,ha,b,hb,e⟩
  rw [List.append_assoc] at e
  obtain rfl := h.unique ha hu e
  exact k _ ha _ _ hv (List.append_cancel_left e ▸ hb)

lemma Stop.join {A B : Set Word} (h : Stop A) (k : Stop B) : Stop (join A B) :=
  h.chain (fun _ _ => k)

namespace Coin
variable (P : Coin)

def ticket : Word → ℝ
  | [] => 1
  | b::w => (if b then P.up else P.down)*ticket w

@[simp] lemma ticket_nil : P.ticket [] = 1 := rfl
@[simp] lemma ticket_cons (b : Bool) (w : Word) :
    P.ticket (b::w) = (if b then P.up else P.down)*P.ticket w := rfl

lemma ticket_nn (w : Word) : 0 ≤ P.ticket w := by
  induction w with
  | nil => exact zero_le_one
  | cons b w h =>
    exact mul_nonneg (by split;exact P.un;exact P.dn) h

@[simp] lemma ticket_append (u v : Word) :
    P.ticket (u++v) = P.ticket u*P.ticket v := by
  induction u with
  | nil => simp
  | cons b u ih => simp [ih,mul_assoc]

def law : Measure Word :=
  Measure.sum (fun w : Word => ENNReal.ofReal (P.ticket w) • Measure.dirac w)

@[simp] lemma atom (w : Word) : P.law {w} = ENNReal.ofReal (P.ticket w) :=
  Measure.sum_smul_dirac_singleton

lemma full (A : Set Word) :
    P.law A = ∑' w : A, ENNReal.ofReal (P.ticket w) := by
  rw [tsum_subtype A (fun w => ENNReal.ofReal (P.ticket w)),law,Measure.sum_apply _ (word_meas _)]
  refine tsum_congr fun w => ?_
  by_cases q : w ∈ A <;> simp [q]

lemma append (u : Word) (A : Set Word) :
    P.law ((fun v => u++v) '' A) = ENNReal.ofReal (P.ticket u) * P.law A := by
  rw [P.full,P.full,tsum_image (fun w => ENNReal.ofReal (P.ticket w)) (show Function.Injective (fun v => u++v)
    from fun _ _ e => List.append_cancel_left e).injOn,←ENNReal.tsum_mul_left]
  exact tsum_congr fun v => by rw [ticket_append,ENNReal.ofReal_mul (P.ticket_nn _)]

lemma chain_law {A : Set Word} (h : Stop A) (B : Word → Set Word) :
    P.law (chain A B) = ∑' u : A, ENNReal.ofReal (P.ticket u)*P.law (B u) := by
  let T (u : A) := (fun v => u.val++v) '' B u
  have E : chain A B = ⋃ u, T u := by
    ext w
    rw [mem_iUnion]
    exact ⟨fun ⟨u,a,v,b,e⟩ => ⟨⟨u,a⟩,v,b,e⟩,fun ⟨u,v,b,e⟩ => ⟨u,u.property,v,b,e⟩⟩
  have F : Pairwise (Function.onFun Disjoint T) := by
    intro x y ne
    apply Set.disjoint_left.mpr
    rintro w ⟨u,_,e⟩ ⟨v,_,g⟩
    exact ne (Subtype.ext (h.unique x.property y.property (e.trans g.symm)))
  rw [E,measure_iUnion F (fun _ => word_meas _)]
  exact tsum_congr fun u => P.append _ _

lemma join_law {A : Set Word} (h : Stop A) (B : Set Word) :
    P.law (join A B) = P.law A * P.law B := by
  rw [join,P.chain_law h,P.full A,←ENNReal.tsum_mul_right]

end Coin
end KiwiLean.S0009
