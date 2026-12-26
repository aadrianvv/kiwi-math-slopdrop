import KiwiLean.R404.Dec25CorridorPositiveFormula
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-! No coupling and no marginal independence: joint all-YES prices alone
give every fixed finite Boolean-program price, with the same arbitrary
underlying finite measures (even changing with mesh index). -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set MeasureTheory Filter
open scoped Classical Topology BigOperators
noncomputable section

theorem finite_formula_from_positive {Ω I:Type*} [MeasurableSpace Ω] [Fintype I]
    (μ:ℕ→Measure Ω) [∀n,IsFiniteMeasure (μ n)] (E:ℕ→I→Set Ω)
    (me:∀n i,MeasurableSet (E n i))
    (positive:∀A:Finset I,∃p:ℝ,Tendsto (fun n=>(μ n).real (cylinder (E n) A ∅)) atTop (𝓝 p))
    (accept:(I→Bool)→Prop):
    ∃p:ℝ,Tendsto (fun n=>(μ n).real {ω|accept (wireBits (E n) ω)}) atTop (𝓝 p):=by
  classical
  have signed (B:Finset I):∀A:Finset I,∃p:ℝ,Tendsto
      (fun n=>(μ n).real (cylinder (E n) A B)) atTop (𝓝 p):=by
    induction B using Finset.induction_on with
    | empty => exact positive
    | insert i B _ ih =>
      intro A
      obtain ⟨p,hp⟩:=ih A
      obtain ⟨q,hq⟩:=ih (insert i A)
      exact ⟨p-q,(hp.sub hq).congr (fun n=>(split_cylinder (μ n) (E n) (me n i) A B).symm)⟩
  let T:Finset (I→Bool):=Finset.univ.filter accept
  choose p hp using fun b:I→Bool=>signed (downBits b) (upBits b)
  refine ⟨∑b∈T,p b,(tendsto_finsetSum T fun b _=>hp b).congr ?_⟩
  intro n
  rw [←wireSetMass (μ n) (E n) (me n) T]
  apply congrArg (μ n).real
  ext ω
  simp only [T,mem_ofPred_eq,Finset.mem_filter,Finset.mem_univ,true_and]

#print axioms finite_formula_from_positive
end
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
