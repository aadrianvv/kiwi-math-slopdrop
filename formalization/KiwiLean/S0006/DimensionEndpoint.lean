import KiwiLean.S0006.ProbabilityEndpoint
import KiwiLean.S0006.Starbody

/-! S0006: the explicit dimension-indexed Euclidean starbody.  The L² product
ℝ × ℝ^(n−1) is equipped with its actual Euclidean inner product, not the
max norm. Its finite dimension is exactly n. -/
namespace KiwiLean.S0006
open scoped ENNReal symmDiff
open Set MeasureTheory WithLp

abbrev TransverseSpace (n : ℕ) := EuclideanSpace ℝ (Fin (n-1))
abbrev AmbientSpace (n : ℕ) := WithLp 2 (ℝ × TransverseSpace n)

noncomputable def counterexample (n : ℕ) : Set (AmbientSpace n) :=
  hourglass (axis (TransverseSpace n))

lemma dimension_ambient (n : ℕ) (hn : 1 ≤ n) : Module.finrank ℝ (AmbientSpace n) = n := by
  calc
    _ = Module.finrank ℝ (ℝ × TransverseSpace n) := (WithLp.linearEquiv 2 ℝ (ℝ × TransverseSpace n)).finrank_eq
    _ = 1+(n-1) := by rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    _ = n := by omega

lemma dimension_transverse (n : ℕ) : Module.finrank ℝ (TransverseSpace n) = n-1 := finrank_euclideanSpace_fin

/-- Universal onset for the volume-distance estimate; n≥N also implies at
least one transverse dimension. -/
theorem dimension_threshold : ∃ N : ℕ, ∀ n ≥ N,
    1 ≤ Module.finrank ℝ (TransverseSpace n) ∧
      250*rho^(Module.finrank ℝ (TransverseSpace n)) ≤ 1/3 := by
  obtain ⟨N,hN⟩ := eventually_high_dimension
  refine ⟨N+2,?_⟩
  intro n hn
  rw [dimension_transverse]
  exact ⟨by omega,hN _ (by omega)⟩

/-- Geometry portion of the exact theorem, including positive finite volume,
central symmetry, positive radial radius and real-analytic regular boundary,
zero centroid, and the 1/10 relative distance bound against every compact
convex competitor (including the empty set). -/
theorem geometry_endpoint (n : ℕ) (hn : 250*rho^(n-1) ≤ 1/3) :
    let T := counterexample n
    IsCompact T ∧
    (0 < (volume : Measure (AmbientSpace n)) T ∧ volume T < ⊤) ∧
    (∀ x : AmbientSpace n, x ∈ T ↔ -x ∈ T) ∧
    StarConvex ℝ (0 : AmbientSpace n) T ∧
    (⨍ x in T, x) = 0 ∧
    (∃ r : Metric.sphere (0:AmbientSpace n) 1 → ℝ, Continuous r ∧
      (∀ u, 0 < r u) ∧ ∀ (u : Metric.sphere (0:AmbientSpace n) 1) (t : ℝ), 0 ≤ t → (t • (u : AmbientSpace n) ∈ T ↔ t ≤ r u)) ∧
    (∃ U : Set (AmbientSpace n), ∃ f : AmbientSpace n → ℝ,
      IsOpen U ∧ frontier T = U ∩ f ⁻¹' ({0} : Set ℝ) ∧
      ∀ x ∈ frontier T, AnalyticAt ℝ f x ∧ Function.Surjective (fderiv ℝ f x)) ∧
    ∀ D : Set (AmbientSpace n), IsCompact D → Convex ℝ D →
      (volume : Measure (AmbientSpace n)).real (T ∆ D) / volume.real T ≥ 1/10 := by
  dsimp only
  let e := axis (TransverseSpace n)
  have he : ‖e‖ = 1 := axis_unit
  have hmass := hourglass_mass_pos e
  have hfin := hourglass_mass_finite e he
  have hreal : 0 < volume.real (hourglass e) := ENNReal.toReal_pos hmass.ne' hfin.ne
  have hr := analytic_regular_boundary e he
  refine ⟨hourglass_compact e he,⟨hmass,hfin⟩,hourglass_symmetric e,hourglass_star e,
    hourglass_centroid e, ⟨radialRadius e,radialRadius_continuous e he,radialRadius_pos e he,radial_hourglass e he⟩,
    ⟨{0}ᶜ,boundaryPoly e,hr⟩,?_⟩
  intro D hDc hDv
  apply (le_div_iff₀ hreal).2
  have hd := euclidean_body_distance (F := TransverseSpace n)
    (by simpa only [dimension_transverse] using hn) hDc hDv
  change (1/10:ℝ)*volume.real (hourglass e) ≤ volume.real (hourglass e ∆ D)
  linarith

end KiwiLean.S0006
