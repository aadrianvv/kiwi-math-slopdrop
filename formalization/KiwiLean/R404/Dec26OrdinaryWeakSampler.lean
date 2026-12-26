import KiwiLean.R404.Dec26OrdinaryWeakDiagonal
import KiwiLean.R404.Dec26OrdinaryConditionalSampler
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! A weak law on a complete separable metric space can be realized on
the limiting sample times one uniform interval, with convergence in
probability on that same sample. Finite continuity cells construct the
couplings, and the original conditional kernel samples their second
coordinates without changing their first coordinates. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryCouple
open Set Filter MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal Topology
variable {E : Type*} [MetricSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]

theorem same_sample_from_weak {P : ProbabilityMeasure E} {Pn : ℕ → ProbabilityMeasure E}
    (conv : Tendsto Pn atTop (𝓝 P)) : ∃ U : ℕ → E × I → E,
    (∀ n, MeasurePreserving (U n) (P.toMeasure.prod volume) (Pn n).toMeasure) ∧
    TendstoInMeasure (P.toMeasure.prod (volume : Measure I)) U atTop Prod.fst := by
  let : Nonempty E := nonempty_of_isProbabilityMeasure P.toMeasure
  obtain ⟨t, tl, tr, small⟩ := couplings_from_weak conv
  have pm (n : ℕ) : MeasurePreserving (id : E → E) P.toMeasure ((t n).toMeasure.map Prod.fst) :=
    ⟨measurable_id,Measure.map_id.trans (tl n).symm⟩
  choose F mp bit using fun n => OrdinaryGraph.sample_over_observation P.toMeasure (t n).toMeasure
    Prod.fst measurable_fst id (pm n)
  refine ⟨fun n z => (F n z).2,fun n => (show MeasurePreserving (Prod.snd : E × E → E)
    (t n).toMeasure (Pn n).toMeasure from ⟨measurable_snd,tr n⟩).comp (mp n),?_⟩
  apply tendstoInMeasure_iff_dist.mpr
  intro ε ep
  apply (small ε ep).congr
  intro n
  let S : Set (E × E) := {w | ε ≤ dist w.1 w.2}
  have me : MeasurableSet S := measurableSet_le measurable_const (measurable_fst.dist measurable_snd)
  calc
    (t n).toMeasure S = (P.toMeasure.prod volume) ((F n) ⁻¹' S) :=
      ((mp n).measure_preimage me.nullMeasurableSet).symm
    _ = _ := measure_congr (by
      filter_upwards [bit n] with z eq
      change (ε ≤ dist (F n z).1 (F n z).2) = (ε ≤ dist (F n z).2 z.1)
      change (F n z).1 = z.1 at eq
      rw [eq,dist_comm])

#print axioms same_sample_from_weak
end KiwiLean.R404.OrdinaryCouple
end

