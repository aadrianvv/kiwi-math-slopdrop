import KiwiLean.R404.RingRoughRouteCauchy

/-! Any regular pair of radii works for all the tuple entries.
The mesh coupling only needs each of the individual two-terminal
observations for almost every sampled tuple. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

def RankedRoadReads {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : ℕ → Ω → Config) : Prop :=
  ∀ γ : ℝ, 0 < γ → ∀ k : ℕ, ∀ᵐ y : Tuple k, ∀ j : Fin k,
    Rim.RoadReads μ G meshRadius (fun n => points γ n y j)

theorem ranked_conditioning_from_comparisons {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (charts : DomainCharts) (prices : Rim.RoadPrices)
    (G : ℕ → Ω → Config) (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical))
    {e γ : ℝ} (ep : 0 < e) (gp : 0 < γ) {k : ℕ} (y : Tuple k) (inj : Function.Injective y)
    (roads : ∀ j, Rim.RadialComparison μ G meshRadius (fun n => points γ n y j)) :
    ∃ ρ : ℝ, 0 < ρ ∧ 4*ρ < e ∧ Pairwise (fun i j => 7*ρ < γ*dist (y i) (y j)) ∧
      ∃ᶠ η in 𝓝[>] (0:ℝ), 0 < η ∧ η < ρ/4 ∧
        eventCauchy μ (fun n => G n ⁻¹' tupleRings γ ρ η y n) ∧
          ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ Bridge.mass (tupleRings γ ρ η y n) := by
  obtain ⟨B,bc,outer⟩ := Rim.regular_surface prices
  choose! E ec reg using outer
  obtain ⟨ρ,pr,small,far,good,inner⟩ := calibrated_ring_radii y inj ep gp B bc E ec
  refine ⟨ρ,pr,small,far,inner.mono ?_⟩
  rintro η ⟨lp,near,ok⟩
  have wide : 4*η < ρ := by linarith
  obtain ⟨c,cp,mass⟩ := ranked_rings_floor_from_rectangles charts lp (by linarith : 2*η < ρ) k
  refine ⟨lp,near,?_,c,cp,?_⟩
  · have all := event_cauchy_all μ
      (fun j => Rim.placedRadial G meshRadius (fun n => points γ n y j) ρ η)
      (fun j => (roads j).regular_cauchy prices law mesh_big lp wide
        (reg ρ good η ok lp wide))
    convert all using 1
    funext n
    ext ω
    simp [tupleRings,Rim.rings,Rim.placedRadial]
  filter_upwards [mesh_big.eventually mass,separated_disks gp pr far] with n pos sep
  exact pos _ (Finset.card_image_le.trans (by simp)) sep

theorem ranked_conditioning_from_roads {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (charts : DomainCharts) (prices : Rim.RoadPrices)
    (G : ℕ → Ω → Config) (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical))
    {e γ : ℝ} (ep : 0 < e) (gp : 0 < γ) {k : ℕ} (y : Tuple k) (inj : Function.Injective y)
    (roads : ∀ j, Rim.RoadReads μ G meshRadius (fun n => points γ n y j)) :
    ∃ ρ : ℝ, 0 < ρ ∧ 4*ρ < e ∧ Pairwise (fun i j => 7*ρ < γ*dist (y i) (y j)) ∧
      ∃ᶠ η in 𝓝[>] (0:ℝ), 0 < η ∧ η < ρ/4 ∧
        eventCauchy μ (fun n => G n ⁻¹' tupleRings γ ρ η y n) ∧
          ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ Bridge.mass (tupleRings γ ρ η y n) :=
  ranked_conditioning_from_comparisons μ charts prices G law ep gp y inj
    (fun j => Rim.comparison_of_roads charts law mesh_big (roads j))

#print axioms ranked_conditioning_from_roads
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
