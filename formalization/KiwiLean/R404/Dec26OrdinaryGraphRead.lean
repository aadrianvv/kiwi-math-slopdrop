import KiwiLean.R404.Dec26OrdinaryGraphCoupling
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! No limiting law for the observed second variable, or invariance of
the limiting first-coordinate law, has to be separately supplied. The
first marginal is identified by uniqueness of the weak limit. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryGraph
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology
variable {Ω E Y : Type*} [MeasurableSpace Ω] [MetricSpace E] [MetricSpace Y]
    [MeasurableSpace E] [MeasurableSpace Y] [BorelSpace E] [BorelSpace Y]
    [SecondCountableTopology E] [SecondCountableTopology Y] [CompleteSpace E] [CompleteSpace Y]

theorem graph_read_of_weak (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure E) [IsProbabilityMeasure ν] (Z : ℕ → Ω → E × Y)
    (mz : ∀ n, Measurable (Z n)) (X : Ω → E) (mx : Measurable X)
    (g : E → Y) (mg : Measurable g)
    (weak : TendstoInDistribution Z atTop (fun x => (x,g x)) (fun _ => μ) ν)
    (first : TendstoInMeasure μ (fun n z => (Z n z).1) atTop X) :
    TendstoInMeasure μ (fun n z => (Z n z).2) atTop (fun z => g (X z)) := by
  let G (x : E) := (x,g x)
  have mG : Measurable G := measurable_id.prodMk mg
  let ps (n : ℕ) : ProbabilityMeasure (E × Y) := ⟨μ.map (Z n),inferInstance⟩
  let q : ProbabilityMeasure (E × Y) := ⟨ν.map G,inferInstance⟩
  have pm (n : ℕ) : MeasurePreserving (Z n) μ (ps n : Measure (E × Y)) := ⟨mz n,rfl⟩
  have gm : MeasurePreserving G ν (q : Measure (E × Y)) := ⟨mG,rfl⟩
  have w1 := weak.continuous_comp (continuous_fst : Continuous (Prod.fst : E × Y → E))
  have w2 := first.tendstoInDistribution (fun n => (measurable_fst.comp (mz n)).aemeasurable)
  have xm : MeasurePreserving X μ ν := by
    refine ⟨mx,?_⟩
    have eq := tendstoInDistribution_unique (fun n x => (Z n x).1) w2 w1
    change μ.map X = ν.map id at eq
    simpa only [Measure.map_id] using eq
  have support : ∀ᵐ z ∂(q : Measure (E × Y)), z.2 = g z.1 := by
    change ∀ᵐ z ∂ν.map G, z.2 = g z.1
    exact (ae_map_iff mG.aemeasurable (measurableSet_eq_fun measurable_snd (mg.comp measurable_fst))).mpr
      (Eventually.of_forall (fun _ => rfl))
  exact coupled_from_graph μ Z (G ∘ X) ps q pm (gm.comp xm) weak.tendsto first
    (fun a h => borel_graph_core q g mg support h)

#print axioms graph_read_of_weak
end KiwiLean.R404.OrdinaryGraph
end
