import KiwiLean.R033.ReplicaSelectedRatio
import KiwiLean.R033.PhysicalSetTransport
/-! Full distribution-free transport of any marked row statistic, not just
a set probability. The denominator is the very same physical event. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem replica_selected_expectation (F:FBM.{0} (1/2)){Y:Type}[MeasurableSpace Y]
    (W:Measure Y)[IsProbabilityMeasure W](e:ℕ→Y→F.Ω×F.Ω)
    (noise:∀i,MeasurePreserving (e i) W (F.μ.prod F.μ))(H:ℕ)
    (d:Fin (prefixCover H)→Prop)[DecidablePred d](S:Set ℝ)(ne:S.Nonempty)
    (k h:ℝ→ℝ)(ck:Continuous k)(ch:Continuous h)
    (f:({i//¬d i}→Y)→ℝ)(mf:Measurable f):
    let N:=prefixCover H
    let B:=zeroResidual F H
    let R:ℝ:=(H:ℝ)+2
    let pos:(0:ℝ)<2:=by norm_num
    let rp:0<R:=by dsimp only [R];positivity
    let V:=Measure.pi fun _:Fin (N+1)=>W
    let L:=(Measure.pi (fun _:Subtype d=>F.μ)).prod B.μ
    let PW:=(Measure.pi (fun _:{j//¬d j}=>W)).prod (L.prod L)
    let m:=fun (i:{j//¬d j})=>e i.val.val
    let G:=doubleSection (pairedReads m) (selectedKacWindow F pos rp N B d S k) (selectedKacWindow F pos rp N B d S h)
    let A:=replicaPairEvent F H e S k h
    (∫z in A,f (fun i=>z i.val.castSucc) ∂V)/V.real A=(∫z in G,f z.1 ∂PW)/PW.real G:=by
  let N:=prefixCover H
  let R:ℝ:=(H:ℝ)+2
  let pos:(0:ℝ)<2:=by norm_num
  have rp:0<R:=by dsimp only [R];positivity
  let B:=zeroResidual F H
  let Mk:=fun s:ℝ→ℝ=>selectedKacWindow F pos rp N B d S s
  let u:=fun j:{i//¬d i}=>e j.val.val
  let G:=doubleSection (pairedReads u) (Mk k) (Mk h)
  let Q:=markedRowCoordinates d e
  have U:=pairedReads_law (fun _:{i//¬d i}=>W) (fun _:{i//¬d i}=>F.μ) u (fun i=>noise i.val.val)
  have mG:MeasurableSet G:=doubleSection_meas U.measurable
    (selectedKacWindow_law F window_chain_ready pos rp N B d S ne k ck).1
    (selectedKacWindow_law F window_chain_ready pos rp N B d S ne h ch).1
  have P:=marked_row_coordinates_law W F.μ e noise d
  have E:=replica_pair_pullback F H e S k h d
  let g:=fun z:({i//¬d i}→Y)×(((Subtype d→F.Ω)×F.Ω)×((Subtype d→F.Ω)×F.Ω))=>f z.1
  have I:=physical_set_transport P mG (show Measurable g from mf.comp measurable_fst)
  have mass:=congrArg ENNReal.toReal (P.measure_preimage mG.nullMeasurableSet)
  dsimp only
  rw [E]
  change ((∫z in Q ⁻¹' G,g (Q z) ∂_)/((Measure.pi (fun _:Fin (N+1)=>W)) (Q ⁻¹' G)).toReal)=_
  rw [I,mass];rfl
#print axioms replica_selected_expectation
end KiwiLean.R033
