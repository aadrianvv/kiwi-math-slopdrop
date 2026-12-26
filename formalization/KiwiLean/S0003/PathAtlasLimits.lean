import KiwiLean.S0003.AtlasCoverLimits
import KiwiLean.S0003.PathPassage

/-! Path-space form of the conditional cover theorem. The observable
is the actual first cover time, with either open or closed balls. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory ProbabilityTheory Arrangement
open scoped Topology

variable {M Ω ι α : Type*} [PseudoMetricSpace M] [CompactSpace M] [MeasurableSpace Ω] [LinearOrder α]
  {P : ι → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
  {X : ι → Ω → C(ℝ,M)} {r a : ι → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
  {d : ℕ} {A : ℝ} {J : Type*} [Fintype J]
  {U : J → Set (Coord d)} {B : J → Coord d → Chart d}

theorem path_atlas_limits (paths : ∀ i, Measurable (X i)) (hd : 3 ≤ d) (hr : Tendsto r l (𝓝[>] 0)) (scale : ∀ᶠ i in l, 0 < a i)
    (regions : ∀ j, ChartRegion (U j) (B j))
    (boundary : ∀ j, volume (frontier (U j)) = 0)
    (hA : A = atlasVolume U B * gumbelIntensity d) (ha : 0 < A)
    (samples : ∀ x : ℝ, ∃ ζ : ℝ → ℝ, Tendsto ζ (𝓝[>] 0) (𝓝 0) ∧
      ∀ᶠ c in 𝓝[>] (0:ℝ), ∃ (G : ι → Mesh α) (z : ι → α → M) (ρ : ι → ℝ),
        (∀ᶠ i in l, ∀ y : M, ∃ j ∈ (G i).sites, dist y (z i j) + ρ i < r i) ∧
        Nonempty (AtlasSample P G
          (fun i j => vacancy (fun w => ⇑(X i w)) ((center d A (r i) + x)/a i) (ρ i) (z i j))
          U B r A x (ζ c) c l) ∧
        Nonempty (AtlasSample P G
          (fun i j => vacancy (fun w => ⇑(X i w)) ((center d A (r i) + x)/a i) (r i) (z i j))
          U B r A x 0 c l))
    (strict : Bool)
    {Y : ι → Ω → ℝ} (eq : ∀ i, Y i = fluctuation d A (fun w => ⇑(X i w)) (r i) (a i) strict)
    {C : ℝ} (hC : 0 ≤ C)
    (lower : ∀ q : ℝ, 0 < q → ∃ K : ℝ, ∀ᶠ i in l, ∀ t > 0, t ≤ center d A (r i) / 2 →
      Tail.Lower α (P i) (fun w => ⇑(X i w)) d A (r i) (a i) C t (K * log (1/r i) ^ (-q)))
    (upper : ∀ᶠ i in l, Tail.Upper α (P i) (fun w => ⇑(X i w)) d A (r i) (a i) C) :
    (∀ x, Tendsto (fun i => (P i).real {w | Y i w ≤ x}) l (𝓝 (gumbelCDF x))) ∧
    (∀ p : ℝ, 0 < p → Tendsto (fun i => ∫ w, |Y i w| ^ p ∂P i) l
      (𝓝 (∫ t, |Gumbel.value t| ^ p ∂Gumbel.law))) ∧
    Tendsto (fun i => ∫ w, Y i w ∂P i) l (𝓝 Real.eulerMascheroniConstant) ∧
    Tendsto (fun i => variance (Y i) (P i)) l (𝓝 (π^2/6)) := by
  refine atlas_cover_limits hd hr scale regions boundary hA ha samples strict eq ?_
    hC lower upper
  intro i
  rw [eq i]
  exact measurable_fluctuation (paths i) _ _ _ _ _

#print axioms path_atlas_limits
end KiwiLean.S0003
