import KiwiLean.R405.DiskDeckCyclic
import KiwiLean.R405.ParabolicSurfaceLifts

/-! # Actual fibers of a universal cover from a real deck flow
The covering need not be assumed regular. Transitivity of its deck group
comes from the original simply-connected lifting problem; discreteness comes
from one original injective sheet. A single positive period works for every
fiber and both directions, unless the original projection itself is injective.
-/
namespace KiwiLean.R405
open Set Filter Function Topology
noncomputable section

theorem universal_one_parameter_fibers {E X:Type*} [TopologicalSpace E] [TopologicalSpace X]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (p:E→X) (hp:IsCoveringMap p) (L:ℝ→E→E) (h0:∀z,L 0 z=z)
    (ha:∀s t z,L (s+t) z=L s (L t z)) (o:E) (hc:ContinuousAt (fun s => L s o) 0)
    (free:∀t,L t o=o→t=0) (all:∀d:deck p,∃t:ℝ,∀z,(d:E≃ₜE) z=L t z) :
    Injective p ∨ ∃T:ℝ,0<T ∧ ∀x y,p x=p y ↔ ∃k:ℤ,L (k*T) x=y := by
  obtain ⟨r,per⟩:=covering_flow_periods_cyclic p hp L h0 ha o hc free
  have fib (x y:E):p x=p y ↔ ∃k:ℤ,L (k*r) x=y := by
    constructor
    · intro eq
      obtain ⟨d,hd⟩:=ParabolicCertificate.universal_deck_transitive hp eq
      obtain ⟨t,ht⟩:=all d
      have atper :∀z,p (L t z)=p z := fun z=>(congrArg p (ht z).symm).trans (congrFun d.2 z)
      obtain ⟨k,hk⟩:=(per t).mp atper
      exact ⟨k,by rw [hk,←ht,hd]⟩
    · rintro ⟨k,rfl⟩;exact ((per _).mpr ⟨k,rfl⟩ x).symm
  rcases lt_trichotomy r 0 with neg|rr|pos
  · right
    refine ⟨-r,neg_pos.mpr neg,fun x y=> (fib x y).trans ?_⟩
    constructor <;> rintro ⟨k,hk⟩ <;> refine ⟨-k,?_⟩
    · simpa only [Int.cast_neg,neg_mul_neg] using hk
    · simpa only [Int.cast_neg,neg_mul,mul_neg] using hk
  · left;intro x y eq
    obtain ⟨k,hk⟩:=(fib x y).mp eq
    simpa only [rr,mul_zero,h0] using hk
  · exact Or.inr ⟨r,pos,fib⟩

#print axioms universal_one_parameter_fibers
end
end KiwiLean.R405
