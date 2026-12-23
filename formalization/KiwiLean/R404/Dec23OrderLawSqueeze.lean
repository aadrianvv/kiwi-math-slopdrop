import KiwiLean.R404.Dec23OrderLawCompact
/-! Genuine double squeeze: laws for each fixed pair of bracketing
scales determine the intermediate law as the two spatial slopes merge.
No quantitative continuity in time or microscopic pivot estimate. -/
noncomputable section
namespace KiwiLean.R404.OrderedRead
open Set Filter MeasureTheory Metric
open scoped ENNReal Topology
variable {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompactSpace X]
theorem two_scale_squeeze {r:X→X→Prop}(closedR:IsClosed {z:X×X|r z.1 z.2})
    (anti:∀{u v:ProbabilityMeasure X},Dom r u v→Dom r v u→u=v)
    (low high:ℕ→ℕ→ProbabilityMeasure X)(x:ℕ→ProbabilityMeasure X)
    (bot top:ℕ→ProbabilityMeasure X)(v:ProbabilityMeasure X)
    (botLimit:Tendsto bot atTop (𝓝 v))(topLimit:Tendsto top atTop (𝓝 v))
    (lowLimit:∀k,Tendsto (low k) atTop (𝓝 (bot k)))(highLimit:∀k,Tendsto (high k) atTop (𝓝 (top k)))
    (shadow:∀k,∀ᶠ n in atTop,Dom r (low k n) (x n) ∧ Dom r (x n) (high k n)):
    Tendsto x atTop (𝓝 v):=by
  apply Filter.tendsto_of_subseq_tendsto
  intro ns sub
  obtain ⟨w,_,j,ij,near⟩:=isCompact_univ.tendsto_subseq (fun i=>mem_univ (x (ns i)))
  have fine:=sub.comp ij.tendsto_atTop
  have below (k:ℕ):Dom r (bot k) w:=dom_limit closedR ((lowLimit k).comp fine) near
    (fine.eventually ((shadow k).mono (fun _ z=>z.1)))
  have above (k:ℕ):Dom r w (top k):=dom_limit closedR near ((highLimit k).comp fine)
    (fine.eventually ((shadow k).mono (fun _ z=>z.2)))
  have equal:w=v:=anti (dom_limit closedR tendsto_const_nhds topLimit (Eventually.of_forall above))
    (dom_limit closedR botLimit tendsto_const_nhds (Eventually.of_forall below))
  exact ⟨j,equal ▸ near⟩
#print axioms two_scale_squeeze
end KiwiLean.R404.OrderedRead