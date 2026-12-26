import KiwiLean.R033.TruncatedDecisions
import KiwiLean.R033.PrefixResampling
/-! Genuine finite-to-infinite accepted proposal invariance using compact
proxy tests and an iterated tail estimate. Only finite proxies need be
boundary-null: infinite-horizon survival can have empty interior. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter
open scoped ENNReal MeasureTheory Topology

theorem update_disagreements {X Y:Type} (A B:Set (X×Y)):
   {z|prefixUpdate A z≠prefixUpdate B z}⊆prefixCandidate ⁻¹' ((A\B)∪(B\A)):=by
  classical
  intro z h
  change prefixCandidate z∈(A\B)∪(B\A)
  by_cases a:prefixCandidate z∈A <;>by_cases b:prefixCandidate z∈B
  · exact False.elim (h (by simp [prefixUpdate,a,b]))
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨b,a⟩
  · exact False.elim (h (by simp [prefixUpdate,a,b]))

theorem truncated_prefix_invariance {X Y:Type} [MetricSpace X][MetricSpace Y]
    [SecondCountableTopology X][SecondCountableTopology Y]
    [MeasurableSpace X][BorelSpace X][MeasurableSpace Y][BorelSpace Y]
    (Pn:ℕ→ProbabilityMeasure (X×Y))(P:ProbabilityMeasure (X×Y))(γ:ProbabilityMeasure X)
    (weak:Tendsto Pn atTop (𝓝 P))(An C:ℕ→Set (X×Y))(A:Set (X×Y))
    (mn:∀n,MeasurableSet (An n))(mc:∀j,MeasurableSet (C j))(ma:MeasurableSet A)
    (inv:∀n,prefixUpdateKernel (γ:Measure X) (An n) ∘ₘ (Pn n:Measure (X×Y))=Pn n)
    (null:∀j,((P.prod γ):Measure ((X×Y)×X)) (frontier (prefixCandidate ⁻¹' C j))=0)
    (e d:ℕ→ℝ≥0∞)(ez:Tendsto e atTop (𝓝 0))(dz:Tendsto d atTop (𝓝 0))
    (tail:∀j,∀ᶠ n in atTop,((Pn n).prod γ:Measure ((X×Y)×X))
             (prefixCandidate ⁻¹' ((An n\C j)∪(C j\An n)))≤e j)
    (tailLimit:∀j,((P.prod γ):Measure ((X×Y)×X))
             (prefixCandidate ⁻¹' ((C j\A)∪(A\C j)))≤d j):
    prefixUpdateKernel (γ:Measure X) A ∘ₘ (P:Measure (X×Y))=P:=by
  classical
  let Q:=P.prod γ
  let Qn:=fun n=>(Pn n).prod γ
  have pq:Tendsto Qn atTop (𝓝 Q):=ProbabilityMeasure.continuous_prod.tendsto _ |>.comp (weak.prodMk_nhds (tendsto_const_nhds (x:=γ)))
  have D(j:ℕ):∀ᵐx ∂(Q:Measure ((X×Y)×X)),ContinuousAt (prefixUpdate (C j)) x:=by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp (null j)] with z hz
    exact splice_continuous_off_boundary prefixCandidate Prod.fst (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
      continuous_fst (prefixCandidate ⁻¹' C j) hz
  have h:=weak_decisions_by_truncation pq (fun n=>prefixUpdate (An n)) (prefixUpdate A) (fun j=>prefixUpdate (C j))
      (fun n=>prefixUpdate_meas (mn n)) (prefixUpdate_meas ma) (fun j=>prefixUpdate_meas (mc j)) D e d ez dz
      (fun j=>(tail j).mono (fun n H=>(measure_mono (update_disagreements (An n) (C j))).trans H))
      (fun j=>(measure_mono (update_disagreements (C j) A)).trans (tailLimit j))
  have id(n):(Qn n).map (prefixUpdate (An n))=Pn n:=by
    apply Subtype.ext
    exact (prefixKernel_realization (Pn n:Measure (X×Y)) (γ:Measure X) (mn n)).symm.trans (inv n)
  simp_rw [id] at h
  have eq:Q.map (prefixUpdate A)=P:=tendsto_nhds_unique h weak
  rw [prefixKernel_realization (P:Measure (X×Y)) (γ:Measure X) ma]
  exact congrArg (fun M:ProbabilityMeasure (X×Y)=>(M:Measure (X×Y))) eq

#print axioms truncated_prefix_invariance
end KiwiLean.R033
