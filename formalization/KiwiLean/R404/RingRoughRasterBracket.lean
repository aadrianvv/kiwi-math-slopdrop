import KiwiLean.R404.RingRoughRaster

/-! Choose a single finite raster between the two prescribed paddings.
No continuity threshold of a masked or repainted crossing is required.
The comparison is simultaneous over all configurations. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R404.GPSRoom
open scoped Topology Classical

def Bracket (S : Finset Index) (t u : ℝ) (T : S → PixelTest) : Prop :=
  ∀ᶠ n in atTop, ∀ w : Config,
    (w ∈ simultaneous S t n → ∀ i, (T i).read (meshRadius n) w) ∧
    ((∀ i, (T i).read (meshRadius n) w) → w ∈ simultaneous S u n)

theorem bracket_exists (S : Finset Index) {t u : ℝ} (tp : 0 < t) (tu : t < u) (u1 : u < 1) :
    ∃ T : S → PixelTest, Bracket S t u T := by
  obtain ⟨T,ok⟩ := simultaneous_raster (fun i : S => pad t i) (fun i => pad u i)
    (fun i => easier i tp tu u1) meshRadius mesh_pos mesh_big
  refine ⟨T,?_⟩
  filter_upwards [ok] with n test
  intro w
  exact ⟨fun h => (test w).1 (fun i => h i i.property),
    fun h i hi => (test w).2 h ⟨i,hi⟩⟩

def rasterCount {S : Finset Index} {k : ℕ} (e γ δ : ℝ) (T : S → PixelTest)
    (B : Finset Site) (y : Tuple k) (σ : Fin k → Bool) (n : ℕ) :=
  {ω | ∀ i, ω ∈ rasterPainted γ δ B y (T i) σ n} ∩
    {ω | ∀ j, ω ∈ singleSpan e γ δ y σ j n}

theorem bracket_count {S : Finset Index} {k : ℕ} {t u : ℝ} {T : S → PixelTest}
    (bracket : Bracket S t u T) (e γ δ : ℝ) (B : Finset Site) (y : Tuple k) :
    ∀ᶠ n in atTop, ∀ σ, paintedCount e γ δ S B y t σ n ⊆ rasterCount e γ δ T B y σ n ∧
      rasterCount e γ δ T B y σ n ⊆ paintedCount e γ δ S B y u σ n := by
  filter_upwards [bracket] with n test
  intro σ
  have eq (p : ℝ) : paintedCount e γ δ S B y p σ n =
      tuplePaint γ δ y σ n ⁻¹' guard S B γ p n ∩ {ω | ∀ j, ω ∈ singleSpan e γ δ y σ j n} := by
    ext ω
    simp [paintedCount,crossings,singleSpan]
  rw [eq,eq]
  constructor
  · exact inter_subset_inter (fun ω h =>
      (test (mask ⌊γ*meshRadius n⌋₊ B (tuplePaint γ δ y σ n ω))).1 h) Subset.rfl
  exact inter_subset_inter (fun ω h =>
    (test (mask ⌊γ*meshRadius n⌋₊ B (tuplePaint γ δ y σ n ω))).2 h) Subset.rfl

theorem raster_pattern {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {G : ℕ → Ω → Config} {k : ℕ} {e γ ρ δ η : ℝ} {y : Tuple k} {S : Finset Index}
    {B : Finset Site} {T : S → PixelTest}
    (cond : eventCauchy μ (fun n => G n ⁻¹' tupleRings γ ρ η y n))
    (clear : ∀ i, rasterClear γ δ B y (T i))
    (read : ∀ i pair, eventCauchy μ (fun n => G n ⁻¹' rasterSignal γ δ B y (T i) pair n))
    (span : ∀ σ j, eventCauchy μ (fun n => G n ⁻¹' singleSpan e γ δ y σ j n)) (σ : Fin k → Bool) :
    ∃ v, Tendsto (fun n => μ.real (G n ⁻¹' (tupleRings γ ρ η y n ∩ rasterCount e γ δ T B y σ n)))
      atTop (𝓝 v) := by
  have a := event_cauchy_all μ (fun i : S => fun n => G n ⁻¹' rasterPainted γ δ B y (T i) σ n)
    (fun i => raster_cauchy μ (G:=G) (clear i) (read i) σ)
  have b := event_cauchy_all μ (fun j => fun n => G n ⁻¹' singleSpan e γ δ y σ j n) (span σ)
  exact eventCauchy_has_mass μ (Seam.Arms.cauchy_inter μ cond (Seam.Arms.cauchy_inter μ a b))

#print axioms bracket_exists
#print axioms bracket_count
#print axioms raster_pattern
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
