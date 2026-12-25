import Mathlib.MeasureTheory.Measure.Portmanteau
/-! An upper Portmanteau bound plus the correct marginal prices on CLOSED
events forces all their finite joint prices. No boundary-null sets or
independence. Applies to a local GPS crossing law at one fixed negative time. -/
noncomputable section
namespace KiwiLean.R404.ClosedJoint
open Set Filter Topology MeasureTheory
open scoped ENNReal
variable {X I : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
def Upper (l:Filter I)(p:I→ProbabilityMeasure X)(u:ProbabilityMeasure X):Prop:=
 ∀ A:Set X, IsClosed A → ∀ e:ℝ, 0<e → ∀ᶠ i in l, (p i:Measure X).real A ≤ (u:Measure X).real A+e
def Price (l:Filter I)(p:I→ProbabilityMeasure X)(u:ProbabilityMeasure X)(A:Set X):Prop:=
 Tendsto (fun i=>(p i:Measure X).real A) l (𝓝 ((u:Measure X).real A))
theorem Upper.inter_price {l:Filter I}{p:I→ProbabilityMeasure X}{u:ProbabilityMeasure X}
    (upper:Upper l p u){A B:Set X}(ca:IsClosed A)(cb:IsClosed B)
    (pa:Price l p u A)(pb:Price l p u B):Price l p u (A∩B):= by
  apply Metric.tendsto_nhds.mpr
  intro e ep
  have ep4:0<e/4:=by positivity
  filter_upwards [upper _ (ca.inter cb) _ ep4,upper _ (ca.union cb) _ ep4,
    Metric.tendsto_nhds.mp pa _ ep4,Metric.tendsto_nhds.mp pb _ ep4] with i hi hu ha hb
  rw [Real.dist_eq,abs_lt] at ha hb ⊢
  have I:=measureReal_union_add_inter (μ:=(p i:Measure X)) (s:=A) cb.measurableSet
  have J:=measureReal_union_add_inter (μ:=(u:Measure X)) (s:=A) cb.measurableSet
  constructor <;> linarith only [hi,hu,ha.1,hb.1,ep,I,J]
def allIn {Q:Type*}(E:Q→Set X)(S:Finset Q):Set X:={x|∀i∈S,x∈E i}
omit [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem closed_allIn {Q:Type*}(E:Q→Set X)(c:∀i,IsClosed (E i))(S:Finset Q):IsClosed (allIn E S):= by
  have h: allIn E S=⋂i: S,E i.val:=by ext x; simp [allIn]
  rw [h];exact isClosed_iInter (fun i=>c i.val)
theorem Upper.finite_prices {l:Filter I}{p:I→ProbabilityMeasure X}{u:ProbabilityMeasure X}
    (upper:Upper l p u){Q:Type*}(E:Q→Set X)(c:∀i,IsClosed (E i))(m:∀i,Price l p u (E i))(S:Finset Q):
    Price l p u (allIn E S):=by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [Price,allIn] using (tendsto_const_nhds (x:=(1:ℝ)) (f:=l))
  | @insert a T _ ih =>
    have eq: allIn E (insert a T)=E a∩allIn E T:=by ext; simp [allIn]
    rw [eq];exact upper.inter_price (c a) (closed_allIn E c _) (m a) ih
theorem upper_of_weak [HasOuterApproxClosed X] {l:Filter I}{p:I→ProbabilityMeasure X}{u:ProbabilityMeasure X}
    (h:Tendsto p l (𝓝 u)):Upper l p u:=by
 intro A c e ep
 let v:=(u:Measure X).real A+e
 have cap:(u:Measure X) A<ENNReal.ofReal v:=by
   rw [←ENNReal.ofReal_toReal (measure_ne_top (u:Measure X) A)]
   exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg measureReal_nonneg).mpr (lt_add_of_pos_right _ ep)
 have H:=Filter.eventually_lt_of_limsup_lt ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h c).trans_lt cap)
 exact H.mono (fun _ z=>(ENNReal.toReal_lt_of_lt_ofReal z).le)
#print axioms upper_of_weak
#print axioms Upper.finite_prices
end KiwiLean.R404.ClosedJoint

