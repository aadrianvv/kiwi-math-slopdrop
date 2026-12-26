import KiwiLean.S0003.AtlasMass
import KiwiLean.S0003.MeshCoverLimits

/-! The two grid radii have the same final intensity as the resolution
parameter vanishes. The comparison uses the determinant integral over
the atlas, so the resulting Gumbel shift contains no chart parameters. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory Arrangement
open scoped Topology

variable {ι J α Ω M : Type*} [Fintype J] [LinearOrder α] [MeasurableSpace Ω]
  [PseudoMetricSpace M] {d : ℕ} {U : J → Set (Coord d)} {B : J → Coord d → Chart d}
  {l : Filter ι} {r t : ι → ℝ} {P : ι → Measure Ω} {X : ι → Ω → ℝ → M}
  {A : ℝ}

theorem cluster_mean_limit (hd : 3 ≤ d) (regions : ∀ j, ChartRegion (U j) (B j))
    (hA : A = atlasVolume U B * gumbelIntensity d) (ha : 0 < A)
    (x : ℝ) {ζ : ℝ → ℝ} (hz : Tendsto ζ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun c => clusterMean U B A x (ζ c) c) (𝓝[>] 0) (𝓝 (exp (-x))) := by
  have H := (((hz.const_mul ((d-2:ℕ):ℝ)).const_add (-x)).rexp.div_const A).mul
    (atlas_limit hd regions)
  rw [mul_zero,add_zero,← hA,div_mul_cancel₀ _ ha.ne'] at H
  exact H

theorem atlas_tested (hd : 3 ≤ d) (regions : ∀ j, ChartRegion (U j) (B j))
    (hA : A = atlasVolume U B * gumbelIntensity d) (ha : 0 < A)
    (x : ℝ) {ζ : ℝ → ℝ} (hz : Tendsto ζ (𝓝[>] 0) (𝓝 0))
    (meshes : ∀ᶠ c in 𝓝[>] (0:ℝ), ∃ (G : ι → Mesh α) (z : ι → α → M) (ρ : ι → ℝ),
      (∀ᶠ i in l, ∀ y : M, ∃ j ∈ (G i).sites, dist y (z i j) + ρ i < r i) ∧
      Surveyed P G (fun i j => vacancy (X i) (t i) (ρ i) (z i j)) l
        (clusterMean U B A x (ζ c) c) ∧
      Surveyed P G (fun i j => vacancy (X i) (t i) (r i) (z i j)) l
        (clusterMean U B A x 0 c)) :
    Tested α P X t r l (exp (-x)) :=
  ⟨_,_,cluster_mean_limit hd regions hA ha x hz,
    cluster_mean_limit hd regions hA ha x (tendsto_const_nhds (x := 0)),meshes⟩

end KiwiLean.S0003
