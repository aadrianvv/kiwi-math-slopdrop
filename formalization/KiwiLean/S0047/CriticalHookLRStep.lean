import KiwiLean.S0047.CriticalHookLRPolynomial
import KiwiLean.S0047.CriticalHookLRRestricted
import KiwiLean.S0047.CriticalHookTabWeight
import KiwiLean.S0047.CriticalHookYoungCorners
import KiwiLean.S0047.CriticalHookPieriSingle
import KiwiLean.S0047.CriticalHookPieriShapes

/-! Multiplication by `h₁` on the *literal skew generating function* gives
one-box branching for the LR coefficients of the actual staircase block. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl TauCeti Finset MvPolynomial YoungGraph
open YoungDiagram (ofPartition)
noncomputable section
open scoped Classical

lemma lr_poly_level {m r:ℕ} (a:Level m r) (n:ℕ) :
  skewSchurPoly n ℤ a.val (staircase m)=∑b:Nat.Partition r,(lrWeight a b:ℤ) • schurPoly (Fin n) ℤ b := by
  have deg : a.val.card+r=(staircase m).card:=by
    have H:=card_sdiff_add_card_eq_card (s:=a.val.cells) (t:=(staircase m).cells) a.property.1
    have J:=a.property.2;change ((staircase m).cells\a.val.cells).card=r at J
    change a.val.cells.card+r=(staircase m).cells.card;omega
  let A:=a.val.toPartition rfl
  let Z:Nat.Partition (a.val.card+r):=(staircase m).toPartition deg.symm
  have H:=true_skew_lr n A Z
  simpa only [A,Z,trueLRPoly,lrCount,lrWeight,YoungDiagram.ofPartition_toPartition] using H

lemma simple_horizontal {r:ℕ} (b:Nat.Partition r) (q:Nat.Partition (r+1)) :
  (ofPartition q).InterlacedBy (ofPartition b) ↔ partitionDiagram b≤partitionDiagram q := by
  have sz:(ofPartition q).card=(ofPartition b).card+1:=by simp [YoungDiagram.card_ofPartition]
  rw [YoungDiagram.interlacedBy_iff,←geometric_interlace];constructor
  · intro h;exact h.1
  · intro h;obtain ⟨x,_,e⟩:=YoungGraph.one_more h sz;refine ⟨h,?_⟩
    intro u hu nu v hv nv _;change u∈(partitionDiagram q).cells at hu;change v∈(partitionDiagram q).cells at hv
    rw [e,mem_insert] at hu hv;exact (hu.resolve_right nu).trans (hv.resolve_right nv).symm

theorem lr_isolated_step {m r:ℕ} (p:Level m r) (q:Level m (r+1)) (l:Link p q) (w:Nat.Partition (r+1)) :
   lrWeight q w=∑b:Nat.Partition r,if partitionDiagram b≤partitionDiagram w then lrWeight p b else 0 := by
  obtain ⟨x,cx,eq⟩:=l
  let C (z:Nat.Partition (r+1)):ℤ:=∑b:Nat.Partition r,if partitionDiagram b≤partitionDiagram z then (lrWeight p b:ℤ) else 0
  have poly:skewSchurPoly (r+1) ℤ q.val (staircase m)=hsymm (Fin (r+1)) ℤ 1*skewSchurPoly (r+1) ℤ p.val (staircase m) := by
    rw [descend_uniq cx eq,isolated_skew_polynomial p x cx,hsymm_one,mul_comm]
  have ident:(∑z:Nat.Partition (r+1),(lrWeight q z:ℤ) • schurPoly (Fin (r+1)) ℤ z)=∑z:Nat.Partition (r+1),C z • schurPoly (Fin (r+1)) ℤ z := by
    rw [←lr_poly_level,poly,lr_poly_level,Finset.mul_sum]
    calc
      _ = ∑b:Nat.Partition r,∑z:Nat.Partition (r+1), (if partitionDiagram b≤partitionDiagram z then (lrWeight p b:ℤ) else 0) • schurPoly (Fin (r+1)) ℤ z := by
        apply Finset.sum_congr rfl;intro b _
        apply (single_pieri_weighted b (r+1) 1 (lrWeight p b:ℤ)).trans
        apply Finset.sum_congr rfl;intro z _
        rw [propext (simple_horizontal b z)]
      _ = _ := by
        rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro z _
        exact (Finset.sum_smul ..).symm
  have f:= (Fintype.linearIndependent_iffₛ.mp (linearIndependent_schurPoly (σ:=Fin (r+1)) (R:=ℤ) (show r+1≤Fintype.card (Fin (r+1)) by simp)) (fun z:Nat.Partition (r+1)=>(lrWeight q z:ℤ)) C ident) w
  dsimp [C] at f;exact_mod_cast f

#print axioms lr_isolated_step
end
end KiwiLean.S0047.CriticalHook
