import KiwiLean.R033.MovingDecisions
import KiwiLean.R033.PrefixResampling
/-! Passage of the literal accepted/rejected prefix kernels to a
subsequential weak limit. The limit requires ordinary zero mass of
the acceptance boundary under a fresh independent proposal, not
pointwise continuity of the infinite-volume acceptance indicator. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter
open scoped ENNReal MeasureTheory Topology
theorem moving_prefix_invariance {X Y:Type} [MetricSpace X][MetricSpace Y]
    [SecondCountableTopology X][SecondCountableTopology Y]
    [MeasurableSpace X][BorelSpace X][MeasurableSpace Y][BorelSpace Y]
    (Pn:ℕ→ProbabilityMeasure (X×Y))(P:ProbabilityMeasure (X×Y))(γ:ProbabilityMeasure X)
    (weak:Tendsto Pn atTop (𝓝 P))(An:ℕ→Set (X×Y))(A:Set (X×Y))
    (mn:∀n,MeasurableSet (An n))(ma:MeasurableSet A)
    (inv:∀n,prefixUpdateKernel (γ:Measure X) (An n) ∘ₘ (Pn n:Measure (X×Y))=Pn n)
    (null:((P.prod γ):Measure ((X×Y)×X)) (frontier (prefixCandidate ⁻¹' A))=0)
    (tail:Tendsto (fun n=>((Pn n).prod γ:Measure ((X×Y)×X))
             (prefixCandidate ⁻¹' ((An n\A)∪(A\An n)))) atTop (𝓝 0)):
    prefixUpdateKernel (γ:Measure X) A ∘ₘ (P:Measure (X×Y))=P:=by
  classical
  let Q:=P.prod γ
  let Qn:=fun n=>(Pn n).prod γ
  have pq:Tendsto Qn atTop (𝓝 Q):=ProbabilityMeasure.continuous_prod.tendsto _ |>.comp (weak.prodMk_nhds (tendsto_const_nhds (x:=γ)))
  have D:∀ᵐx ∂(Q:Measure ((X×Y)×X)),ContinuousAt (prefixUpdate A) x:=by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with x hx
    apply splice_continuous_off_boundary prefixCandidate Prod.fst (continuous_snd.prodMk (continuous_snd.comp continuous_fst)) continuous_fst (prefixCandidate ⁻¹' A) hx
  have tail':Tendsto (fun n=>(Qn n:Measure ((X×Y)×X)) {x|prefixUpdate (An n) x≠prefixUpdate A x}) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tail (fun _=>bot_le) (fun n=>measure_mono ?_)
    intro z h
    change prefixCandidate z∈(An n\A)∪(A\An n)
    by_cases F:prefixCandidate z∈An n <;>by_cases G:prefixCandidate z∈A
    · exact False.elim (h (by simp [prefixUpdate,F,G]))
    · exact Or.inl ⟨F,G⟩
    · exact Or.inr ⟨G,F⟩
    · exact False.elim (h (by simp [prefixUpdate,F,G]))
  have lim:=weak_moving_decisions pq (fun n=>prefixUpdate (An n)) (prefixUpdate A) (fun n=>prefixUpdate_meas (mn n)) (prefixUpdate_meas ma) D tail'
  have id(n):(Qn n).map (prefixUpdate (An n))=Pn n:=by
    apply Subtype.ext
    exact (prefixKernel_realization (Pn n:Measure (X×Y)) (γ:Measure X) (mn n)).symm.trans (inv n)
  simp_rw [id] at lim
  have eq:Q.map (prefixUpdate A)=P:=tendsto_nhds_unique lim weak
  rw [prefixKernel_realization (P:Measure (X×Y)) (γ:Measure X) ma]
  exact congrArg (fun M:ProbabilityMeasure (X×Y)=>(M:Measure (X×Y))) eq
#print axioms moving_prefix_invariance
end KiwiLean.R033
