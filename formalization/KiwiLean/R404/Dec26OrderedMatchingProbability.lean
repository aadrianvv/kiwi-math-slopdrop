import KiwiLean.R404.Dec26OrderedBagMatch
import Mathlib.MeasureTheory.Measure.Real

/-! No separate count tightness, common ordering across domains, or
measurability of a selected matching is used. Convergence in probability
of the published padded coordinates and a finite limiting listing
suffice for matching of the unlabelled cloud. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open Filter Set MeasureTheory TopologicalSpace
open scoped ENNReal Topology BigOperators Classical
variable {E Ω:Type*} [MetricSpace E] [MeasurableSpace Ω]

private theorem counts_tight (μ:Measure Ω)[IsFiniteMeasure μ](N:Ω→ℕ)(hm:Measurable N):
    Tendsto (fun m:ℕ=>μ.real {x|m<N x}) atTop (𝓝 0):=by
  let D:ℕ→Set Ω:=fun m=>{x|m<N x}
  have me (m:ℕ):MeasurableSet (D m):=hm ((Set.to_countable (Ioi m)).measurableSet)
  have ant:Antitone D:=fun _ _ h _ g=>lt_of_le_of_lt h g
  have none:(⋂m,D m)=∅:=by
    apply eq_empty_iff_forall_notMem.mpr
    intro x h
    exact (lt_irrefl (N x)) ((mem_iInter.mp h) (N x))
  have lim:=tendsto_measure_iInter_atTop (μ:=μ) (fun m=>(me m).nullMeasurableSet)
     ant (Exists.intro 0 (measure_ne_top μ (D 0)))
  rw [none,measure_empty] at lim
  exact (ENNReal.tendsto_toReal_zero_iff (fun n=>measure_ne_top μ (D n))).mpr lim

theorem matching_in_probability_from_coordinates (μ:Measure Ω)[IsFiniteMeasure μ]
    (F:ℕ→Ω→Bag (E:=E))(G:Ω→Bag (E:=E))
    (listF:∀n x,FiniteListing (F n x))(listG:∀x,FiniteListing (G x))
    (ml:Measurable fun x=>(listG x).length)(pad:NonemptyCompacts E){c:ℝ}(cp:0<c)
    (sepF:∀ᶠ n in atTop,∀x,∀C∈F n x,c≤dist C pad)
    (sepG:∀x,∀C∈G x,c≤dist C pad)
    (each:∀j,TendstoInMeasure μ (fun n x=>(listF n x).padded pad j) atTop
         (fun x=>(listG x).padded pad j)):
    ∀r:ℝ,0<r→Tendsto (fun n=>μ {x|¬matched (F n x) (G x) r}) atTop (𝓝 0):=by
  intro r rp
  apply (ENNReal.tendsto_toReal_zero_iff (fun n=>measure_ne_top μ {x|¬matched (F n x) (G x) r})).mp
  change Tendsto (fun n=>μ.real {x|¬matched (F n x) (G x) r}) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε pos
  have ep:0<ε/3:=by linarith
  obtain ⟨M,small⟩:=((counts_tight μ _ ml).eventually_lt_const ep).exists
  let W (j:Fin (M+1))(n:ℕ):Set Ω:={x|min r c≤
      dist ((listF n x).padded pad j.val) ((listG x).padded pad j.val)}
  have wlim(j:Fin (M+1)):Tendsto (fun n=>μ.real (W j n)) atTop (𝓝 0):=
    tendstoInMeasure_iff_measureReal_dist.mp (each j.val) _ (lt_min rp cp)
  have sumlim:Tendsto (fun n=>∑j,μ.real (W j n)) atTop (𝓝 0):=by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun j _=>wlim j)
  filter_upwards [sepF,sumlim.eventually_lt_const ep] with n separate sum
  have sub:{x|¬matched (F n x) (G x) r}⊆ {x|M<(listG x).length}∪⋃j:Fin (M+1),W j n:=by
    intro x bad
    by_contra outside
    have length:(listG x).length≤M:=le_of_not_gt (fun h=>outside (.inl h))
    apply bad
    apply matching_of_initial_window (listF n x) (listG x) pad length (separate x) (sepG x)
    intro j hj
    exact lt_of_not_ge (fun g=>outside (.inr (mem_iUnion.mpr ⟨⟨j,by omega⟩,g⟩)))
  have ub:μ.real {x|¬matched (F n x) (G x) r}≤
       μ.real {x|M<(listG x).length} + ∑j,μ.real (W j n):=
    (measureReal_mono sub).trans ((measureReal_union_le ..).trans
      (add_le_add_right (measureReal_iUnion_fintype_le _) _))
  rw [Real.dist_0_eq_abs,abs_of_nonneg measureReal_nonneg]
  linarith

#print axioms matching_in_probability_from_coordinates
end KiwiLean.R404.GPSRoom
end
