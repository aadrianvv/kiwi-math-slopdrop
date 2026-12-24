import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.Sequences

/-! No Skorohod or conditional distribution existence axiom: closed-frontier
mesh graph reads are identified on the support of *each actual joint weak
subsequence*. Every point in that support is a limit of genuinely possible
records at diverging mesh indices. Only the ordinary unmarked marginal
needs a weak convergence input; the finite decoded bits need not be
given as a (continuous or discontinuous) function of the mesh records. -/
noncomputable section
open Real Set Function Filter MeasureTheory Metric
open scoped ENNReal Topology Classical
namespace KiwiLean.R404.GPSRead
variable {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem support_by_records (p:ℕ→ProbabilityMeasure X) (μ:ProbabilityMeasure X)
    (conv:Tendsto p atTop (𝓝 μ)) (actual:ℕ→Set X)
    (full:∀n,(p n:Measure X) (actual n)ᶜ=0) {x:X} (inS:x∈(μ:Measure X).support):
    ∃n:ℕ→ℕ,∃y:ℕ→X,Tendsto n atTop atTop ∧ (∀k,y k∈actual (n k)) ∧ Tendsto y atTop (𝓝 x):=by
  let e:=fun k:ℕ=>1/((k:ℝ)+1)
  have ep(k:ℕ):0<e k:=by dsimp only [e];positivity
  have pick(k:ℕ):∃m≥k,∃y∈actual m,dist y x<e k:=by
    by_contra! no
    let B:=ball x (e k)
    have pos:0<(μ:Measure X) B:=(Measure.mem_support_iff_forall _).mp inS B (Metric.ball_mem_nhds _ (ep k))
    have eventually:∀ᶠ i in atTop,(p i:Measure X) B≤0:=by
      filter_upwards [eventually_ge_atTop k] with i hi
      apply (measure_mono (show B⊆(actual i)ᶜ from fun y hy inA=>(no i hi y inA).not_gt (Metric.mem_ball.mp hy))).trans (full i).le
    exact pos.not_ge ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto conv isOpen_ball).trans (liminf_le_of_frequently_le eventually.frequently))
  choose n un y hy jump using pick
  refine ⟨n,y,tendsto_atTop_mono un tendsto_id,hy,?_⟩
  apply Metric.tendsto_nhds.mpr;intro δ d0
  have limit:Tendsto e atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  exact (limit.eventually_lt tendsto_const_nhds d0).mono (fun k less=>(jump k).trans less)

variable {B:Type*} [MetricSpace B] [MeasurableSpace B] [BorelSpace B]
  [SecondCountableTopology X] [SecondCountableTopology B]

omit [MetricSpace X] [BorelSpace X] [MetricSpace B] [BorelSpace B] [SecondCountableTopology X] [SecondCountableTopology B] in
private theorem graph_eq (q:ProbabilityMeasure (X×B)) (m:ProbabilityMeasure X) (f:X→B) (mf:Measurable f)
    (fst:q.map Prod.fst=m) (ae:∀ᵐ z ∂(q:Measure (X×B)),z.2=f z.1):q=m.map (fun x=>(x,f x)):=by
  let s:=fun x:X=>(x,f x)
  have sm:Measurable s:=measurable_id.prodMk mf
  have agree:(@id (X×B))=ᵐ[(q:Measure (X×B))] s ∘ Prod.fst:=ae.mono (fun _ H=>Prod.ext rfl H)
  apply Subtype.ext;change (q:Measure (X×B))=(m:Measure X).map s
  rw [←fst,ProbabilityMeasure.toMeasure_map,Measure.map_map sm measurable_fst,←Measure.map_congr agree,Measure.map_id]

/-- Extended mapping theorem for moving genuine mesh records. There is
no independent coupling of observations and no assumed convergence of
their joint Boolean truth table. -/
theorem weak_record_read [CompleteSpace X] [CompactSpace B]
    (p:ℕ→ProbabilityMeasure (X×B)) (m:ProbabilityMeasure X)
    (first:Tendsto (fun n=>(p n).map Prod.fst) atTop (𝓝 m))
    (f:X→B) (mf:Measurable f) (good:Set X) (pg:(m:Measure X) goodᶜ=0)
    (S:ℕ→Set (X×B)) (full:∀n,(p n:Measure (X×B)) (S n)ᶜ=0)
    (stable:∀x∈good,∀b:B,∀n:ℕ→ℕ,Tendsto n atTop atTop→∀v:ℕ→X×B,
      (∀k,v k∈S (n k))→Tendsto v atTop (𝓝 (x,b))→b=f x):
    Tendsto p atTop (𝓝 (m.map (fun x=>(x,f x)))):=by
  let rows:=fun n=>(p n).map Prod.fst
  have K:IsCompact (closure (Set.range rows)):=first.isCompact_insert_range.of_isClosed_subset isClosed_closure
    (closure_minimal (subset_insert _ _) first.isCompact_insert_range.isClosed)
  have tight:IsTightMeasureSet {((q:ProbabilityMeasure (X×B)):Measure (X×B))|q∈Set.range p}:=by
    apply IsTightMeasureSet.prodMk
    · apply (isTightMeasureSet_of_isCompact_closure K).subset
      rintro μ ⟨ρ,⟨v,⟨n,en⟩,ev⟩,ep⟩
      refine ⟨rows n,⟨n,rfl⟩,?_⟩
      change ((p n):Measure (X×B)).fst=μ
      exact (congrArg (fun q:ProbabilityMeasure (X×B)=>(q:Measure (X×B)).fst) en).trans ((congrArg Measure.fst ev).trans ep)
    · exact IsTightMeasureSet.of_compactSpace
  have pre:=isCompact_closure_of_isTightMeasureSet tight
  apply Filter.tendsto_of_subseq_tendsto
  intro ns sub
  obtain ⟨v,_,j,ij,conv⟩:=pre.tendsto_subseq (fun n=>subset_closure (mem_range_self (f:=p) (ns n)))
  have fst:v.map Prod.fst=m:=tendsto_nhds_unique
    (((ProbabilityMeasure.continuous_map (continuous_fst:Continuous (@Prod.fst X B))).tendsto v).comp conv)
    (first.comp (sub.comp ij.tendsto_atTop))
  have g:∀ᵐ y ∂(v:Measure (X×B)),y.1∈good:=by
    apply ae_of_ae_map measurable_fst.aemeasurable
    change ∀ᵐ x ∂(v.map Prod.fst:Measure X),x∈good
    rw [fst];change good∈ae (m:Measure X);simpa only [compl_compl] using (compl_mem_ae_iff.mpr pg)
  have ae:∀ᵐ z ∂(v:Measure (X×B)),z.2=f z.1:=by
    filter_upwards [g,(Measure.support_mem_ae (μ:=(v:Measure (X×B))))] with z gz mz
    obtain ⟨h,y,div,phys,clo⟩:=support_by_records _ v conv (fun n=>S (ns (j n))) (fun n=>full _) mz
    exact stable z.1 gz z.2 _ (sub.comp (ij.tendsto_atTop.comp div)) y phys clo
  refine ⟨j,?_⟩
  exact (graph_eq v m f mf fst ae) ▸ conv

#print axioms support_by_records
#print axioms weak_record_read
end KiwiLean.R404.GPSRead
