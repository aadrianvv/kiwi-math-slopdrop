import KiwiLean.S0006.DimensionEndpoint
import KiwiLean.S0006.SamplingTransfer

/-! S0006, Rademacher–Vempala central and affine plane testing counterexample.
The ambient model is the genuine n-dimensional Euclidean L² product. All
measures are Lebesgue/Haar volume; `uniformIn T` divides the restricted volume
by its total mass. Products of this law are iid draws in T. -/
namespace KiwiLean.S0006
open scoped ENNReal symmDiff
open Set MeasureTheory WithLp

/-- The full lead theorem, including both sampled-plane tests and the
regular real-analytic boundary. The explicit witness is in the Euclidean
space ℝ × ℝ^(n−1) equipped with its L² inner product. -/
theorem complete_counterexample :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N,
      ∃ T : Set (AmbientSpace n),
        Module.finrank ℝ (AmbientSpace n) = n ∧
        IsCompact T ∧
        (0 < (volume : Measure (AmbientSpace n)) T ∧ volume T < ⊤) ∧
        (∀ x : AmbientSpace n, x ∈ T ↔ -x ∈ T) ∧
        StarConvex ℝ (0 : AmbientSpace n) T ∧
        (⨍ x in T, x) = 0 ∧
        (∃ r : Metric.sphere (0:AmbientSpace n) 1 → ℝ, Continuous r ∧
          (∀ u, 0 < r u) ∧ ∀ (u : Metric.sphere (0:AmbientSpace n) 1) (t : ℝ),
            0 ≤ t → (t • (u : AmbientSpace n) ∈ T ↔ t ≤ r u)) ∧
        (∃ U : Set (AmbientSpace n), ∃ f : AmbientSpace n → ℝ,
          IsOpen U ∧ frontier T = U ∩ f ⁻¹' ({0} : Set ℝ) ∧
          ∀ x ∈ frontier T, AnalyticAt ℝ f x ∧ Function.Surjective (fderiv ℝ f x)) ∧
        (∀ D : Set (AmbientSpace n), IsCompact D → Convex ℝ D →
          (volume : Measure (AmbientSpace n)).real (T ∆ D) / volume.real T ≥ 1/10) ∧
        (uniformIn T) univ = 1 ∧
        (uniformIn T).prod (uniformIn T) (centralFailureFor T) ≤
          ENNReal.ofReal (C * Real.exp (-c*n)) ∧
        (uniformIn T).prod ((uniformIn T).prod (uniformIn T)) (affineFailureFor T) ≤
          ENNReal.ofReal (C * Real.exp (-c*n)) := by
  obtain ⟨N,hN⟩ := dimension_threshold
  refine ⟨expFactor,expRate,expFactor_pos,expRate_pos,N,?_⟩
  intro n hn
  have ⟨hm,hthreshold⟩ := hN n hn
  have hn' : 1 ≤ n := by rw [dimension_transverse] at hm; omega
  have hdim := dimension_ambient n hn'
  have heq : Module.finrank ℝ (TransverseSpace n)+1 = n := by rw [dimension_transverse]; omega
  obtain ⟨hc,hvol,hs,hstar,hcentroid,hradial,hanalytic,hdistance⟩ :=
    geometry_endpoint n (by simpa only [dimension_transverse] using hthreshold)
  refine ⟨counterexample n,hdim,hc,hvol,hs,hstar,hcentroid,hradial,hanalytic,hdistance,?_⟩
  have hprob : (ambientUniform (TransverseSpace n)) univ = 1 := measure_univ
  have hcentral := central_failure_exponential (F := TransverseSpace n) hm
  have haffine := affine_failure_exponential (F := TransverseSpace n) hm
  rw [← ambient_central_eq, heq] at hcentral
  rw [← ambient_affine_eq, heq] at haffine
  exact ⟨hprob,hcentral,haffine⟩

#print axioms complete_counterexample
end KiwiLean.S0006
