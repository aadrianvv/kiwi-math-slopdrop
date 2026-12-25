import KiwiLean.R404.Dec25CorridorSourceSqueeze
import KiwiLean.R404.Dec25CorridorCauchyPanel

/-! No limiting law for a moving domain is required, not even a single
reference-domain coupling. Common-sample convergence of fixed lower
brackets, and *only marginal probabilities* of the upper brackets, give
the actual joint Cauchy event. The regular reference threshold takes
care of both contrasts by ordinary similarity of the continuum laws. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology Classical
variable {Ω:Type*} [MeasurableSpace Ω]

theorem cauchy_from_brackets (μ:Measure Ω)[IsFiniteMeasure μ](A:ℕ→Set Ω)
    (L U:ℕ→ℕ→Set Ω)(l u:ℕ→ℝ)(c:ℝ)
    (margLo:∀i,Tendsto (fun n=>μ.real (L i n)) atTop (𝓝 (l i)))
    (margHi:∀i,Tendsto (fun n=>μ.real (U i n)) atTop (𝓝 (u i)))
    (closeL:Tendsto l atTop (𝓝 c))(closeU:Tendsto u atTop (𝓝 c))
    (lower:∀i,eventCauchy μ (L i))
    (fit:∀i,∀ᶠ n in atTop,MeasurableSet (L i n) ∧ L i n⊆A n ∧ A n⊆U i n):
    eventCauchy μ A:=by
  apply eventCauchy_approx μ
  intro ε pos
  obtain ⟨i,hi⟩:=((closeU.sub closeL).eventually_lt_const (show c-c<ε by linarith)).exists
  refine ⟨L i,lower i,?_⟩
  filter_upwards [fit i,((margHi i).sub (margLo i)).eventually_lt_const hi] with n pair sm
  exact (two_rooms_bound μ pair.1 pair.2.1 (Subset.rfl) pair.2.2 (pair.2.1.trans pair.2.2)).trans sm.le

theorem cauchy_from_fixed_similarities {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (μ:Measure Ω)[IsFiniteMeasure μ](A:ℕ→Set Ω)
    (L U:ℕ→ℕ→Set Ω)(KL KU:ℕ→Ω→Compacts (NonemptyCompacts E))
    (c:E)(K:Ω→Compacts (NonemptyCompacts E))(f:Compacts (NonemptyCompacts E)→ℝ)(fc:Continuous f)
    (s t:ℕ→ℝ)(ss:Tendsto s atTop (𝓝 1))(tt:Tendsto t atTop (𝓝 1))
    (q:ℝ)(reg:∀ᵐx ∂μ,f (K x)≠q)(mq:MeasurableSet {x|f (K x)<q})
    (mt:∀i,MeasurableSet {x|f (imageBag c (t i) (K x))<q})
    (ms:∀i,MeasurableSet {x|f (imageBag c (s i) (K x))<q})
    (simL:∀i,μ.real {x|f (KL i x)<q}=μ.real {x|f (imageBag c (s i) (K x))<q})
    (simU:∀i,μ.real {x|f (KU i x)<q}=μ.real {x|f (imageBag c (t i) (K x))<q})
    (lawL:∀i,Tendsto (fun n=>μ.real (errors (L i n) {x|f (KL i x)<q})) atTop (𝓝 0))
    (lawU:∀i,Tendsto (fun n=>μ.real (errors (U i n) {x|f (KU i x)<q})) atTop (𝓝 0))
    (fit:∀i,∀ᶠ n in atTop,MeasurableSet (L i n) ∧ L i n⊆A n ∧ A n⊆U i n):
    eventCauchy μ A:=by
  apply cauchy_from_brackets μ A L U
    (fun i=>μ.real {x|f (imageBag c (s i) (K x))<q})
    (fun i=>μ.real {x|f (imageBag c (t i) (K x))<q}) (μ.real {x|f (K x)<q})
  · intro i;rw [←simL i];exact probability_of_coupled_errors μ (lawL i)
  · intro i;rw [←simU i];exact probability_of_coupled_errors μ (lawU i)
  · exact similarity_probability μ c K f fc s (fun _=>q) q ss tendsto_const_nhds ms mq reg
  · exact similarity_probability μ c K f fc t (fun _=>q) q tt tendsto_const_nhds mt mq reg
  · intro i;exact eventCauchy_of_read_limit μ _ _ (lawL i)
  · exact fit

#print axioms cauchy_from_brackets
#print axioms cauchy_from_fixed_similarities
end KiwiLean.R404.GPSRoom
end
