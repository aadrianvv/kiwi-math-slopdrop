import KiwiLean.R033.ClippedSparseSection
/-! An arbitrary set of marked dyadic sites can be moved to the first
coordinate of the physical Gaussian probability space. Both the Borel
event and its ordinary probability survive this change of coordinates. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

def selectFront {ι Y W:Type} (p:ι→Prop)[DecidablePred p]
    (z:({i//¬p i}→Y)×((Subtype p→Y)×W)):(ι→Y)×W:=(fillSelection p z.2.1 z.1,z.2.2)

theorem selectFront_law {ι Y W:Type}[Fintype ι][MeasurableSpace Y][MeasurableSpace W]
    (p:ι→Prop)[DecidablePred p](ν:ι→Measure Y)[∀i,IsProbabilityMeasure (ν i)]
    (ρ:Measure W)[IsProbabilityMeasure ρ]:
    MeasurePreserving (selectFront (Y:=Y) (W:=W) p)
      ((Measure.pi (fun i:{j//¬p j}=>ν i.val)).prod ((Measure.pi (fun i:Subtype p=>ν i.val)).prod ρ))
      ((Measure.pi ν).prod ρ):=
  ((fillSelection_law p ν).prod (MeasurePreserving.id ρ)).comp
    ((middle_rewire (Measure.pi (fun i:Subtype p=>ν i.val)) (Measure.pi (fun i:{j//¬p j}=>ν i.val)) ρ).comp Measure.measurePreserving_swap)

def clippedBelow (F:FBM.{0} (1/2)){q b:ℝ}(pos:0<q)(bp:0<b)(n:ℕ)
    (R:PathLaw (windowKernel (cutDyad q b n) b))(S:Set ℝ)(k:ℝ→ℝ):Set ((Fin n→F.Ω)×R.Ω):=
  {z|∀t∈S,clippedChainRead F pos bp n R z.1 z.2 t≤k t}

theorem clippedBelow_meas (F:FBM.{0} (1/2))(chain:WindowChainInput){q b:ℝ}(pos:0<q)(bp:0<b)(n:ℕ)
    (R:PathLaw (windowKernel (cutDyad q b n) b))(S:Set ℝ)(ne:S.Nonempty)(k:ℝ→ℝ)(ck:Continuous k):
    MeasurableSet (clippedBelow F pos bp n R S k):=by
  obtain ⟨Q,T,mT,T0⟩:=chain n (cutDyad q b) (clippedDyadWindow F pos bp) R
  have E:clippedBelow F pos bp n R S k=T ⁻¹' {w:Q.Ω|∀t∈S,Q.X t w≤k t}:=by
    ext z;change (∀t∈S,clippedChainRead F pos bp n R z.1 z.2 t≤k t) ↔ ∀t∈S,Q.X t (T z)≤k t
    constructor
    · intro hz t ht;rw [T0 z t];exact hz t ht
    · intro hz t ht;have hh:=hz t ht;rw [T0 z t] at hh;exact hh
  rw [E];exact mT.measurable (light_window_below_meas Q S ne ck)

def selectedKacWindow (F:FBM.{0} (1/2)){q b:ℝ}(pos:0<q)(bp:0<b)(n:ℕ)
    (R:PathLaw (windowKernel (cutDyad q b n) b))(p:Fin n→Prop)[DecidablePred p](S:Set ℝ)(k:ℝ→ℝ) :=
  (selectFront p) ⁻¹' clippedBelow F pos bp n R S k

theorem selectedKacWindow_law (F:FBM.{0} (1/2))(chain:WindowChainInput){q b:ℝ}(pos:0<q)(bp:0<b)(n:ℕ)
    (R:PathLaw (windowKernel (cutDyad q b n) b))(p:Fin n→Prop)[DecidablePred p](S:Set ℝ)(ne:S.Nonempty)(k:ℝ→ℝ)(ck:Continuous k):
    let B:=selectedKacWindow F pos bp n R p S k
    MeasurableSet B ∧
    ((Measure.pi (fun _:{j//¬p j}=>F.μ)).prod ((Measure.pi (fun _:Subtype p=>F.μ)).prod R.μ)).real B =
      ((Measure.pi (fun _:Fin n=>F.μ)).prod R.μ).real (clippedBelow F pos bp n R S k):=by
  have M:=selectFront_law p (fun _:Fin n=>F.μ) R.μ
  have m:=clippedBelow_meas F chain pos bp n R S ne k ck
  exact ⟨M.measurable m,congrArg ENNReal.toReal (M.measure_preimage m.nullMeasurableSet)⟩
#print axioms selectFront_law
#print axioms selectedKacWindow_law
end KiwiLean.R033
