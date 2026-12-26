import KiwiLean.R404.Dec26OrdinaryTwoPointSource
import KiwiLean.R398.ArmDomain
import KiwiLean.R404.Dec23GPSFiniteReadFrontier
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Compared with a CCK/CLE source, just the unlabelled, one-colour
two-point connectivity relation on the original raw rooms suffices.
All rooms observe the very same field. One regular positive aperture
prices every joint positive interrogation in a finite panel. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set MeasureTheory Filter TopologicalSpace RimRead KiwiLean.R404.OrdinaryRelation
open KiwiLean.R398.Arm (critical)
open scoped ENNReal Topology Classical
attribute [local instance] pairMeas pairBorel
variable {I:Type*}
def redRelationRecord (D:I→Rect)(n:ℕ)(w:Config)(i:I):PairCloud:=redPairCloud (D i) n w
theorem redRelationRecord_measurable (D:I→Rect)(n:ℕ):Measurable (redRelationRecord D n):=
  Measurable.of_eval (fun i=>redPairCloud_measurable (D i) n)
abbrev redRelationLaw (D:I→Rect)(n:ℕ):ProbabilityMeasure (I→PairCloud) :=
  ProbabilityMeasure.map (⟨siteLaw critical,inferInstance⟩:ProbabilityMeasure Config) (redRelationRecord D n)

theorem thin_reads_from_pair_weak [Fintype I](Q:I→Query)(cols:∀i,(Q i).colour=true)
    (Y:ProbabilityMeasure (I→PairCloud))(law:Tendsto (redRelationLaw (fun i=>(Q i).domain)) atTop (𝓝 Y))
    {h:ℝ}(p:0<h):∃d:ℝ,0<d ∧ d<h ∧ ∃v:ℝ,Tendsto (fun n=>(siteLaw critical).real
      {w|∀i,w∈(Q i).openAt d d n}) atTop (𝓝 v) := by
  let f (i:I)(z:I→PairCloud):ℝ:=cheapest (pairScore (Q i)) (pairScore_continuous (Q i)) (z i)
  have cf(i):Continuous (f i):=(continuous_cheapest ..).comp (continuous_apply i)
  obtain ⟨d,hd,clean⟩:=KiwiLean.R404.GPSRead.common_across_counts
    (Ω:=fun _:ℕ=>I→PairCloud) (K:=fun _:ℕ=>I) (fun _=>(Y:Measure (I→PairCloud)))
    (fun _=>f) (fun _ i=>(cf i).measurable) (lt_min p (by norm_num : (0:ℝ)<1))
  let T:Set (I→PairCloud):={z|∀i,f i z<d}
  have topen:IsOpen T:=by
    rw [show T=⋂i,{z|f i z<d} by ext z; simp [T]]
    exact isOpen_iInter_of_finite (fun i=>isOpen_lt (cf i) continuous_const)
  have eq:T=KiwiLean.R404.GPSRead.accepts (fun b=>∀i,b i=true) f (fun _=>d):=by
    ext z;simp [T,KiwiLean.R404.GPSRead.accepts,KiwiLean.R404.GPSRead.bits]
  have zero:(Y:Measure _) (frontier T)=0:=by
    rw [eq]
    exact KiwiLean.R404.GPSRead.graph_null_frontier _ _ _ cf _ (clean 0)
  have cv:=(ENNReal.tendsto_toReal (measure_ne_top (Y:Measure _) T)).comp
    (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' law zero)
  refine ⟨d,hd.1,hd.2.trans_le (min_le_left ..),(Y:Measure _).real T,?_⟩
  apply cv.congr
  intro n
  let D:=fun i=>(Q i).domain
  change (((siteLaw critical).map (redRelationRecord D n)) T).toReal=_
  rw [Measure.map_apply (redRelationRecord_measurable ..) topen.measurableSet]
  apply congrArg ENNReal.toReal;apply congrArg (siteLaw critical)
  ext w
  exact forall_congr' (fun i=>(actual_red_relation (Q i) (cols i) n w
    (hd.2.le.trans (min_le_right ..))).symm)

#print axioms thin_reads_from_pair_weak
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end

