import KiwiLean.R033.MarkedReplicaPullback
import KiwiLean.R033.WindowChainBridge
/-! An observable model of sign survival for the truly retained prefixes.
It is Borel in the joint raw mark/noise rows for arbitrary real-time test
sets; no rational time discretization is inserted into the event. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
def observedPairEvent {Y:Type}(F:FBM (1/2))(H:ℕ)(e:ℕ→Y→F.Ω×F.Ω)
    (S:Set ℝ)(k h:ℝ→ℝ):Set Y:=
  {y | (∀t∈S,(∑j:Fin (prefixCover H),ordinaryRefPulse F j.val ((H:ℝ)+2) (e j.val y).1 t)≤k t) ∧
       (∀t∈S,(∑j:Fin (prefixCover H),ordinaryRefPulse F j.val ((H:ℝ)+2) (e j.val y).2 t)≤h t)}

theorem replica_pair_meas {Y:Type}[MeasurableSpace Y](F:FBM.{0} (1/2))(H:ℕ)
    (e:ℕ→Y→F.Ω×F.Ω)(em:∀i,Measurable (e i))(S:Set ℝ)(ne:S.Nonempty)
    {k h:ℝ→ℝ}(ck:Continuous k)(ch:Continuous h):MeasurableSet (replicaPairEvent F H e S k h):=by
  let N:=prefixCover H
  let q:(0:ℝ)<2:=by norm_num
  let R:ℝ:=(H:ℝ)+2
  have r:0<R:=by dsimp only [R];positivity
  let B:=zeroResidual F H
  let E:=fun f:ℝ→ℝ=>clippedBelow F q r N B S f
  let a:=fun z:Fin (N+1)→Y=>((fun i:Fin N=>(e i.val (z i.castSucc)).1),(e N (z (Fin.last N))).1)
  let b:=fun z:Fin (N+1)→Y=>((fun i:Fin N=>(e i.val (z i.castSucc)).2),(e N (z (Fin.last N))).2)
  have am:Measurable a:=(Measurable.of_eval (fun i:Fin N=>(em i.val).fst.comp (measurable_pi_apply i.castSucc))).prodMk
                                 ((em N).fst.comp (measurable_pi_apply _))
  have bm:Measurable b:=(Measurable.of_eval (fun i:Fin N=>(em i.val).snd.comp (measurable_pi_apply i.castSucc))).prodMk
                                 ((em N).snd.comp (measurable_pi_apply _))
  have delta (x:Fin N→F.Ω)(v:F.Ω)(t:ℝ):
     clippedChainRead F q r N B x v t=∑j:Fin N,ordinaryRefPulse F j.val R (x j) t:=by
    unfold clippedChainRead
    rw [zeroResidual_read,add_zero]
    exact Finset.sum_congr rfl (fun i _=>clipped_refPulse F i.isLt _ _)
  have E':replicaPairEvent F H e S k h=a ⁻¹' E k ∩ b ⁻¹' E h:=by
    ext z
    change _ ↔ (∀t∈S,clippedChainRead F q r N B (a z).1 (a z).2 t≤k t) ∧
                (∀t∈S,clippedChainRead F q r N B (b z).1 (b z).2 t≤h t)
    constructor
    · rintro ⟨x,y⟩
      exact ⟨fun t ht=>(delta _ _ t).le.trans (x t ht),fun t ht=>(delta _ _ t).le.trans (y t ht)⟩
    · rintro ⟨x,y⟩
      exact ⟨fun t ht=>(delta _ _ t).symm.le.trans (x t ht),fun t ht=>(delta _ _ t).symm.le.trans (y t ht)⟩
  rw [E'];exact (am (clippedBelow_meas F window_chain_ready q r N B S ne k ck)).inter
        (bm (clippedBelow_meas F window_chain_ready q r N B S ne h ch))
#print axioms replica_pair_meas
end KiwiLean.R033
