import KiwiLean.R404.Dec24FiniteMeasuredGraphs
import KiwiLean.R404.ShortcutWeakVaryingClock

/-! Assemble per-annulus scalar GPS laws on a common critical state into
the original pair of finite fields (outer and root mass), with the
sequence of real lattice-to-GPS area normalization constants retained.
The raw coordinates need not be independent. -/
noncomputable section
namespace KiwiLean.R404.GPSUnmarked
open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- False selects an outer-window mass and true selects the root-window
mass. The constant `k` need not equal one. No weak limit for the full
input fields is assumed; separate state-and-one-cell limits suffice. -/
theorem calibrated_two_window_fields {X ι : Type*}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [CompleteSpace X] [Fintype ι]
    (P : ℕ → ProbabilityMeasure (X × ((ι × Bool) → ℝ))) (μ : ProbabilityMeasure X)
    (F : X → (ι × Bool) → ℝ) (mf : ∀ j, Measurable (fun x => F x j))
    (states : Tendsto (fun n => (P n).map Prod.fst) atTop (𝓝 μ))
    (each : ∀ j, Tendsto (fun n => (P n).map (fun z => (z.1,z.2 j))) atTop
      (𝓝 (μ.map (fun x => (x,F x j)))))
    {k : ℝ} {kn : ℕ → ℝ} (normalization : Tendsto kn atTop (𝓝 k)) :
    Tendsto (fun n => (P n).map (fun z => (z.1,
      (fun i => kn n * z.2 (i,false)), (fun i => kn n * z.2 (i,true))))) atTop
      (𝓝 (μ.map (fun x => (x,(fun i => k*F x (i,false)),(fun i => k*F x (i,true)))))) := by
  let G := fun x => (x,F x)
  have mG : Measurable G := measurable_id.prodMk (Measurable.of_eval mf)
  have join : Tendsto P atTop (𝓝 (μ.map G)) :=
    finite_measurable_graph_join P μ F mf 0 states each
  let read (a : ℝ) (z : X × ((ι × Bool) → ℝ)) :=
    (z.1,(fun i => a*z.2 (i,false)),(fun i => a*z.2 (i,true)))
  have ct (a : ℝ) : Continuous (read a) := by
    apply continuous_fst.prodMk
    apply Continuous.prodMk
    · exact continuous_pi (fun i => continuous_const.mul ((continuous_apply (i,false)).comp continuous_snd))
    · exact continuous_pi (fun i => continuous_const.mul ((continuous_apply (i,true)).comp continuous_snd))
  have dest : (μ.map G).map (read k) = μ.map (fun x => read k (G x)) := by
    apply Subtype.ext
    exact Measure.map_map (ct k).measurable mG
  change Tendsto (fun n => (P n).map (read (kn n))) atTop (𝓝 (μ.map (fun x => read k (G x))))
  rw [←dest]
  apply tendsto_probabilityMeasure_of_varying_map join (fun n => read (kn n)) (read k)
    (fun n => ⟨(ct _).measurable,rfl⟩) ⟨(ct _).measurable,rfl⟩ ∅ (measure_empty)
  intro j x y along conv _
  have ck := normalization.comp along
  have value (a : ι × Bool) : Tendsto (fun n => (x n).2 a) atTop (𝓝 (y.2 a)) :=
    (((continuous_apply a).comp continuous_snd).tendsto y).comp conv
  exact ((continuous_fst.tendsto y).comp conv).prodMk_nhds
    ((tendsto_pi_nhds.mpr (fun i => ck.mul (value (i,false)))).prodMk_nhds
      (tendsto_pi_nhds.mpr (fun i => ck.mul (value (i,true)))))

#print axioms calibrated_two_window_fields
end KiwiLean.R404.GPSUnmarked
end
