import KiwiLean.R033.MarkedReplicaPullback
import KiwiLean.R033.WindowChainBridge
/-! Exact transport of an arbitrary joint event in selected original rows
while preserving both physical Gaussian sign constraints. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem replica_selected_ratio (F:FBM.{0} (1/2)){Y:Type}[MeasurableSpace Y]
    (W:Measure Y)[IsProbabilityMeasure W](e:ℕ→Y→F.Ω×F.Ω)
    (noise:∀i,MeasurePreserving (e i) W (F.μ.prod F.μ))(H:ℕ)
    (d:Fin (prefixCover H)→Prop)[DecidablePred d](S:Set ℝ)(ne:S.Nonempty)
    (k h:ℝ→ℝ)(ck:Continuous k)(ch:Continuous h)
    (E:Set ({i//¬d i}→Y))(me:MeasurableSet E):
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
    V.real (A∩(fun (z:Fin (N+1)→Y)(i:{j//¬d j})=>z i.val.castSucc) ⁻¹' E)/V.real A=
       PW.real (G∩Prod.fst ⁻¹' E)/PW.real G:=by
  let N:=prefixCover H
  let R:ℝ:=(H:ℝ)+2
  let pos:(0:ℝ)<2:=by norm_num
  have rp:0<R:=by dsimp only [R];positivity
  let B:=zeroResidual F H
  let Mk:=fun f:ℝ→ℝ=>selectedKacWindow F pos rp N B d S f
  let u:=fun i:{j//¬d j}=>e i.val.val
  let G:=doubleSection (pairedReads u) (Mk k) (Mk h)
  let Q:=markedRowCoordinates d e
  let ν:=fun _:{j//¬d j}=>W
  have U:=pairedReads_law ν (fun _:{i//¬d i}=>F.μ) u (fun i=>noise i.val.val)
  have mG:MeasurableSet G:=doubleSection_meas U.measurable
    (selectedKacWindow_law F window_chain_ready pos rp N B d S ne k ck).1
    (selectedKacWindow_law F window_chain_ready pos rp N B d S ne h ch).1
  let PA:=G∩Prod.fst ⁻¹' E
  have mPA:MeasurableSet PA:=mG.inter (measurable_fst me)
  have P:=marked_row_coordinates_law W F.μ e noise d
  have eq:=replica_pair_pullback F H e S k h d
  have V:replicaPairEvent F H e S k h∩(fun (z:Fin (N+1)→Y)(i:{j//¬d j})=>z i.val.castSucc) ⁻¹' E=Q ⁻¹' PA:=by
    rw [eq];rfl
  have F₁:=congrArg ENNReal.toReal (P.measure_preimage mPA.nullMeasurableSet)
  have F₀:=congrArg ENNReal.toReal (P.measure_preimage mG.nullMeasurableSet)
  dsimp only
  rw [V,eq]
  change ((Measure.pi (fun _:Fin (N+1)=>W)) (Q ⁻¹' PA)).toReal/
    ((Measure.pi (fun _:Fin (N+1)=>W)) (Q ⁻¹' G)).toReal=_
  rw [F₁,F₀];rfl
#print axioms replica_selected_ratio
end KiwiLean.R033
