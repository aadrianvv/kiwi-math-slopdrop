import KiwiLean.R033.TerminalSegmentCut
import KiwiLean.R033.InitialMark
import KiwiLean.R033.SelectedLower

/-! Any measurable mark on finitely many original blocks produces a
dominated measure on the two low paths, with no change to the high pair. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory

theorem terminalPair_marked (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    {h k : ℕ} (hk : k ≤ prefixCover h) {S : Set (DyadicWorld F)} (ms : InitialMark F k S) :
    ∃ (L : PathLaw (windowKernel (exp (terminalStart h 0)) (terminalEdge h k)))
      (R : PathLaw (windowKernel (terminalEdge h k) (exp 0)))
      (σ : Measure TwoPaths), IsFiniteMeasure σ ∧ σ ≤ L.rowMeasure.prod L.rowMeasure ∧
      MeasurePreserving (terminalPair F h 0) (W.restrict S) (pairTotal σ R.rowMeasure) := by
  let n := prefixCover h - k
  have a := terminalSegment_law F W ind noise h 0 k
  have b := terminalSegment_law F W ind noise h k n
  rw [terminalEdge_low,Nat.zero_add] at a
  rw [show k+n = prefixCover h from Nat.add_sub_of_le hk,terminalEdge_high] at b
  obtain ⟨L,lo⟩ := a
  obtain ⟨R,hi⟩ := b
  let σ := (W.restrict S).map (terminalSegmentPair F h 0 k)
  have dom : σ ≤ L.rowMeasure.prod L.rowMeasure :=
    (Measure.map_mono Measure.restrict_le_self lo.measurable).trans_eq lo.map_eq
  have pair := terminalSegment_marked ind ms lo.measurable hi
  have out : MeasurePreserving pairOutput (σ.prod (R.rowMeasure.prod R.rowMeasure))
      (pairTotal σ R.rowMeasure) := ⟨pairOutput_meas,rfl⟩
  refine ⟨L,R,σ,inferInstance,dom,?_⟩
  have eq : terminalPair F h 0 = pairOutput ∘ (fun z =>
      (terminalSegmentPair F h 0 k z,terminalSegmentPair F h k n z)) := by
    funext z
    exact Prod.ext (terminalSegment_split F hk false z).symm
      (terminalSegment_split F hk true z).symm
  rw [eq]
  exact out.comp pair

#print axioms terminalPair_marked
end KiwiLean.R033
