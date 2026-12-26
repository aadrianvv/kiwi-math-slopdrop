import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! Forget the limiting quad coordinate in a literal CCK triple
(quad configuration, oriented loop ensemble, ordinary red cluster).
If the quad state and the cluster observation are measurable functions
of the loop ensemble and of the pair, respectively, the resulting
joint weak law is concentrated on a Borel graph of the loops. This is
a projection, not the claim that the cluster functional is continuous. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryGraph
open Set Filter MeasureTheory
open scoped Topology
variable {Ω Γ A E Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    [TopologicalSpace A] [MeasurableSpace A] [TopologicalSpace E] [MeasurableSpace E]
    [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace ((A × E) × Y)] [BorelSpace (E × Y)]

theorem projected_graph (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ρ : Measure Γ) [IsProbabilityMeasure ρ] (T : ℕ → Ω → (A × E) × Y)
    (Q : Γ → A) (L : Γ → E) (B : Γ → Y) (ml : Measurable L) (g : E → Y)
    (mg : Measurable g) (ae : ∀ᵐ z ∂ρ, B z = g (L z))
    (weak : TendstoInDistribution T atTop (fun z => ((Q z,L z),B z)) (fun _ => μ) ρ) :
    TendstoInDistribution (fun n z => ((T n z).1.2,(T n z).2)) atTop (fun e => (e,g e))
      (fun _ => μ) (ρ.map L) := by
  let proj (z : (A × E) × Y) := (z.1.2,z.2)
  have cp : Continuous proj := (continuous_snd.comp continuous_fst).prodMk continuous_snd
  have P := weak.continuous_comp cp
  let G (e : E) := (e,g e)
  have mG : Measurable G := measurable_id.prodMk mg
  have same : ρ.map (fun z => (L z,B z)) = (ρ.map L).map G := by
    rw [Measure.map_map mG ml]
    apply Measure.map_congr
    filter_upwards [ae] with z h
    exact Prod.ext rfl h
  refine ⟨P.forall_aemeasurable,mG.aemeasurable,?_⟩
  let q (n : ℕ) : ProbabilityMeasure (E × Y) := ⟨μ.map (proj ∘ T n), inferInstance⟩
  let F (z : ProbabilityMeasure (E × Y)) : Prop := Tendsto q atTop (𝓝 z)
  have sameP : (⟨ρ.map (fun z => (L z,B z)),inferInstance⟩ : ProbabilityMeasure (E × Y)) =
      (⟨(ρ.map L).map G,inferInstance⟩ : ProbabilityMeasure (E × Y)) := Subtype.ext same
  exact (congrArg F sameP).mp P.tendsto

theorem projected_observation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ρ : Measure Γ) [IsProbabilityMeasure ρ] (T : ℕ → Ω → (A × E) × Y)
    (Q : Γ → A) (L : Γ → E) (B : Γ → Y) (ml : Measurable L)
    (qua : E → A) (mq : Measurable qua) (cluster : A × E → Y) (mc : Measurable cluster)
    (fl : ∀ᵐ z ∂ρ, Q z = qua (L z)) (fb : ∀ᵐ z ∂ρ, B z = cluster (Q z,L z))
    (weak : TendstoInDistribution T atTop (fun z => ((Q z,L z),B z)) (fun _ => μ) ρ) :
    TendstoInDistribution (fun n z => ((T n z).1.2,(T n z).2)) atTop
      (fun e => (e,cluster (qua e,e))) (fun _ => μ) (ρ.map L) := by
  apply projected_graph μ ρ T Q L B ml (fun e => cluster (qua e,e))
    (mc.comp (mq.prodMk measurable_id)) _ weak
  filter_upwards [fl,fb] with z hq hb
  rw [hb,hq]

#print axioms projected_observation
end KiwiLean.R404.OrdinaryGraph
end


