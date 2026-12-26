import KiwiLean.R398.ArmDomain
import KiwiLean.R404.Dec26OpenPairRead
import KiwiLean.R404.Dec26FiniteCriticalJointPrices
import KiwiLean.R404.Dec25CorridorCCKSoftReads

/-! No homothetic-family source, matching of marked clusters, angle
calibration, or domain enlargement is required for these integer rooms.
On only the single *raw closed* room for each query, use the unmarked
free-cluster convergence at the same positive physical cutoff 1/8.
Both colours and overlapping rooms live on the same critical field.
Only one regular width per query is chosen at each tolerance. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead KiwiLean.R404.GPSRoom
open KiwiLean.R398.Arm (critical)
open scoped ENNReal Topology Classical
attribute [local instance] ensembleBorelMeas ensembleBorel

theorem open_prices_from_one_raw_bag {Ω I:Type*}
    [MeasurableSpace Ω][Fintype I](μ:Measure Ω)[IsFiniteMeasure μ]
    (F:ℕ→Ω→Config)(mp:∀n,MeasurePreserving (F n) μ (siteLaw critical))
    (Q:I→Query)(K:I→Ω→CartesianEnsemble)(mk:∀i,Measurable (K i))
    (matching:∀i,∀e:ℝ,0<e→Tendsto (fun n=>μ {x|¬matched
      (colouredRoomBag (mesh n) (room (Q i).domain n) (F n x) (Q i).colour (1/8)) (K i x) e}) atTop (𝓝 0))
    (accept:(I→Bool)→Prop){h:ℝ}(hp:0<h):
    ∃w:I→ℝ,(∀i,0<w i ∧ w i<h) ∧ ∃v:ℝ,Tendsto (fun n=>(siteLaw critical).real
      {x|accept (fun i=>decide (x∈(Q i).openAt (w i) (w i) n))}) atTop (𝓝 v):=by
  let a (i:I)(b:Bool):ℝ×ℝ:=if b then lo (Q i).right else lo (Q i).left
  let z (i:I)(b:Bool):ℝ×ℝ:=if b then hi (Q i).right else hi (Q i).left
  have gap (i:I):AxisGap (a i false) (z i false) (a i true) (z i true) (1/2):=by
    obtain (h|h|h|h):=positive_axis_gap (Q i).left_active (Q i).right_active (Q i).apart
    · exact Or.inl (by change (hi (Q i).left).1+1/2≤(lo (Q i).right).1;linarith)
    · exact Or.inr (Or.inl (by change (hi (Q i).right).1+1/2≤(lo (Q i).left).1;linarith))
    · exact Or.inr (Or.inr (Or.inl (by change (hi (Q i).left).2+1/2≤(lo (Q i).right).2;linarith)))
    · exact Or.inr (Or.inr (Or.inr (by change (hi (Q i).right).2+1/2≤(lo (Q i).left).2;linarith)))
  have read (i:I) : ∃w:ℝ,0<w ∧ w<h ∧
       eventCauchy μ (fun n=>F n ⁻¹' (Q i).openAt w w n):=by
    apply cck_soft_reads μ F (fun n=>(mp n).measurable) (room (Q i).domain) mesh
      (Q i).colour (a i) (z i) (g:=1/2) (by norm_num) hp (gap i) (K i) (mk i)
    norm_num only [show (1/2:ℝ)/4=1/8 by norm_num]
    exact matching i
  choose w pos small good using read
  refine ⟨w,fun i=>⟨pos i,small i⟩,?_⟩
  exact finite_prices_from_common_coupling μ (siteLaw critical) F mp (fun i=>(Q i).openAt (w i) (w i))
    (fun i n=>measurable_colourCross ..) good accept

#print axioms open_prices_from_one_raw_bag
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
