import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
/-! Simultaneous convergence for finitely many closed observations from
individual marginals and the ordinary weak probability law. No continuity
of indicators, boundary-zero assumption, or joint pattern prior. -/
noncomputable section
namespace KiwiLean.R404.ClosedObservation
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
variable {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {p:ℕ→ProbabilityMeasure X}{u:ProbabilityMeasure X}
theorem closed_upper (lim:Tendsto p atTop (𝓝 u)){A:Set X}(ac:IsClosed A){v:ℝ}
    (upper:(u:Measure X).real A<v):∀ᶠ n in atTop,(p n:Measure X).real A<v:=by
  have cap:(u:Measure X) A<ENNReal.ofReal v:=by
    rw [←ENNReal.ofReal_toReal (measure_ne_top (u:Measure X) A)]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg measureReal_nonneg).mpr upper
  have H:=eventually_lt_of_limsup_lt ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto lim ac).trans_lt cap)
  exact H.mono (fun n h=>ENNReal.toReal_lt_of_lt_ofReal h)

def Good (p:ℕ→ProbabilityMeasure X) (u:ProbabilityMeasure X) (S:Set X):Prop:=
  Tendsto (fun n=>(p n:Measure X).real S) atTop (𝓝 ((u:Measure X).real S))
theorem inter_good (lim:Tendsto p atTop (𝓝 u)){A B:Set X}(ca:IsClosed A) (cb:IsClosed B)
    (ga:Good p u A) (gb:Good p u B):Good p u (A∩B):=by
  apply tendsto_order.mpr
  constructor
  · intro l below
    let e:=((u:Measure X).real (A∩B)-l)/3
    have ep:0<e:=by dsimp only [e];linarith
    have upper:=closed_upper lim (ca.union cb) (lt_add_of_pos_right ((u:Measure X).real (A∪B)) ep)
    have low: (u:Measure X).real A+(u:Measure X).real B-e<(u:Measure X).real A+(u:Measure X).real B:=sub_lt_self _ ep
    filter_upwards [upper,(ga.add gb).eventually (eventually_gt_nhds low)] with n un tot
    have pEq:=measureReal_union_add_inter (μ:=(p n:Measure X)) (s:=A) cb.measurableSet
    have uEq:=measureReal_union_add_inter (μ:=(u:Measure X)) (s:=A) cb.measurableSet
    dsimp only [e] at un tot
    change (u:Measure X).real A+(u:Measure X).real B-((u:Measure X).real (A∩B)-l)/3 < (p n:Measure X).real A+(p n:Measure X).real B at tot
    linarith only [un,tot,pEq,uEq,below]
  · intro l bound
    exact closed_upper lim (ca.inter cb) bound

theorem finite_good {I:Type*}(lim:Tendsto p atTop (𝓝 u)) (A:I→Set X)
    (closed:∀i,IsClosed (A i)) (single:∀i,Good p u (A i)) (S:Finset I):
    Good p u {x|∀i∈S,x∈A i}:=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp [Good]
  | @insert i S _ ih=>
    have h:{x|∀j∈insert i S,x∈A j}=A i∩{x|∀j∈S,x∈A j}:=by ext x;simp
    have e:{x|∀j∈S,x∈A j}=⋂j∈S,A j:=by ext x;simp
    rw [h]
    exact inter_good lim (closed i) (e ▸ isClosed_iInter (fun j=>isClosed_iInter (fun _=>closed j))) (single i) ih
#print axioms inter_good
#print axioms finite_good
end KiwiLean.R404.ClosedObservation