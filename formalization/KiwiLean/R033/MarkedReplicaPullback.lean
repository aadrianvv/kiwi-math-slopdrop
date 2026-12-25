import KiwiLean.R033.MarkedRowCoordinates
import KiwiLean.R033.SelectedPhysicalWindow
import KiwiLean.R033.ClippedReferenceValue
import KiwiLean.R033.DoubleSection
/-! Pull back both true signed Gaussian survival events to independent
full original replicas, retaining an arbitrary subset of raw coupled marks.
The last, partially cropped block is included. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

def replicaPairEvent {Y:Type}(F:FBM (1/2))(H:ℕ)(e:ℕ→Y→F.Ω×F.Ω)
    (S:Set ℝ)(k h:ℝ→ℝ):Set (Fin (prefixCover H+1)→Y):=
 {z | (∀t∈S,(∑j:Fin (prefixCover H),ordinaryRefPulse F j.val ((H:ℝ)+2) (e j.val (z j.castSucc)).1 t)≤k t) ∧
      (∀t∈S,(∑j:Fin (prefixCover H),ordinaryRefPulse F j.val ((H:ℝ)+2) (e j.val (z j.castSucc)).2 t)≤h t)}

theorem replica_pair_pullback {Y:Type}(F:FBM.{0} (1/2))(H:ℕ)(e:ℕ→Y→F.Ω×F.Ω)
    (S:Set ℝ)(k h:ℝ→ℝ)(p:Fin (prefixCover H)→Prop)[DecidablePred p]:
    let N:=prefixCover H
    let B:=zeroResidual F H
    let R:ℝ:=(H:ℝ)+2
    let q0:(0:ℝ)<2:=by norm_num
    let rp:0<R:=by dsimp only [R];positivity
    let Mk:=fun f:ℝ→ℝ=>selectedKacWindow F q0 rp N B p S f
    let u:=fun (i:{j//¬p j})=>e i.val.val
    replicaPairEvent F H e S k h=(markedRowCoordinates p e) ⁻¹' doubleSection (pairedReads u) (Mk k) (Mk h):=by
  dsimp only
  ext z
  let N:=prefixCover H
  let R:ℝ:=(H:ℝ)+2
  have E (w:Fin N→F.Ω)(a:F.Ω)(t:ℝ):
      clippedChainRead F (by norm_num:(0:ℝ)<2) (by dsimp only [R];positivity:0<R) N (zeroResidual F H) w a t=
        ∑j:Fin N,ordinaryRefPulse F j.val R (w j) t:=by
    unfold clippedChainRead
    rw [zeroResidual_read,add_zero]
    exact Finset.sum_congr rfl (fun i _=>clipped_refPulse F i.isLt _ _)
  let a:=markedRowCoordinates p e z
  let u:=fun (i:{j//¬p j})=>e i.val.val
  have f₁:fillSelection p a.2.1.1 (pairedReads u a.1).1=(fun i=> (e i.val (z i.castSucc)).1):=by
    funext i;by_cases h:p i <;>simp [fillSelection,h,a,markedRowCoordinates,pairedReads,u]
  have f₂:fillSelection p a.2.2.1 (pairedReads u a.1).2=(fun i=> (e i.val (z i.castSucc)).2):=by
    funext i;by_cases h:p i <;>simp [fillSelection,h,a,markedRowCoordinates,pairedReads,u]
  change ((∀t∈S,(∑j:Fin N,ordinaryRefPulse F j.val R (e j.val (z j.castSucc)).1 t)≤k t) ∧
      (∀t∈S,(∑j:Fin N,ordinaryRefPulse F j.val R (e j.val (z j.castSucc)).2 t)≤h t)) ↔
    (∀t∈S,clippedChainRead F _ _ N (zeroResidual F H) (fillSelection p a.2.1.1 (pairedReads u a.1).1) a.2.1.2 t≤k t) ∧
     (∀t∈S,clippedChainRead F _ _ N (zeroResidual F H) (fillSelection p a.2.2.1 (pairedReads u a.1).2) a.2.2.2 t≤h t)
  rw [f₁,f₂]
  constructor
  · rintro ⟨x,y⟩
    exact ⟨fun t ht=>(E _ _ t).le.trans (x t ht),fun t ht=>(E _ _ t).le.trans (y t ht)⟩
  · rintro ⟨x,y⟩
    exact ⟨fun t ht=>(E _ _ t).symm.le.trans (x t ht),fun t ht=>(E _ _ t).symm.le.trans (y t ht)⟩
#print axioms replica_pair_pullback
end KiwiLean.R033
