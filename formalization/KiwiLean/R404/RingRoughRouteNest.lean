import KiwiLean.R404.RingRoughRouteBracket

/-! Strict nesting across different meshes of a coupling. This estimate
is about the actual ranked indicators, even if they have no named
limiting events on the coupling. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
open Set Filter MeasureTheory Clock Corridor Seam.Arms
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom
open scoped Topology Classical

def radialMass (u i N : ℝ) := (siteLaw critical).real (radial (u*N) ⌊i*N⌋₊)

theorem radial_measurable (u i N : ℝ) : MeasurableSet (radial (u*N) ⌊i*N⌋₊) := by
  have read := Pointed.origin_ring_reads (u*N) ⌊i*N⌋₊
  rw [origin_singleton] at read
  exact read.measurableSet (finite_euclideanDisk _)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : ℕ → Ω → Config} {R : ℕ → ℝ} {z : ℕ → Site}

omit [IsFiniteMeasure μ] in
theorem placed_mass (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical))
    (R : ℕ → ℝ) (z : ℕ → Site) (u i : ℝ) (n : ℕ) :
    MeasurableSet (placedRadial G R z u i n) ∧
    μ.real (placedRadial G R z u i n) = radialMass u i (R n) := by
  have F := (measurePreserving_shiftConfig critical (z n)).comp (law n)
  exact ⟨F.measurable (radial_measurable ..),F.measureReal_preimage (radial_measurable ..).nullMeasurableSet⟩

def RadialComparison {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (G : ℕ → Ω → Config) (R : ℕ → ℝ) (z : ℕ → Site) : Prop :=
  ∀ ⦃i j u v ε : ℝ⦄, 0 < i → i < j → 4*j < v → v < u → 0 < ε →
    ∃ O : ℕ → Set Ω, eventCauchy μ O ∧ ∀ᶠ n in atTop,
      μ.real (placedRadial G R z u i n \ O n) ≤ ε ∧ μ.real (O n \ placedRadial G R z v j n) ≤ ε

theorem comparison_of_roads (charts : DomainCharts)
    (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical)) (inf : Tendsto R atTop atTop)
    (read : RoadReads μ G R z) : RadialComparison μ G R z :=
  fun _ _ _ _ _ => road_bracket charts law inf read

theorem RadialComparison.nested_roads (read : RadialComparison μ G R z)
    {i j u v ε : ℝ} (ip : 0 < i) (ij : i < j) (wide : 4*j < v) (vu : v < u) (ep : 0 < ε) :
    ∀ᶠ p : ℕ × ℕ in atTop,
      μ.real (placedRadial G R z u i p.1 \ placedRadial G R z v j p.2) ≤ ε := by
  have tiny : 0 < ε/3 := by positivity
  obtain ⟨O,cauchy,price⟩ := read ip ij wide vu tiny
  filter_upwards [left_mesh.eventually price,right_mesh.eventually price,cauchy _ tiny] with p a b c
  let A := placedRadial G R z u i p.1
  let B := placedRadial G R z v j p.2
  have sub : A \ B ⊆ ((A \ O p.1) ∪ errors (O p.1) (O p.2)) ∪ (O p.2 \ B) := by
    intro x h
    simp only [errors,Set.mem_union,Set.mem_sdiff] at h ⊢
    tauto
  exact (measureReal_mono sub).trans ((measureReal_union_le ..).trans
    ((add_le_add (measureReal_union_le ..) le_rfl).trans
      ((add_le_add (add_le_add a.1 c) b.2).trans (by linarith))))

theorem RadialComparison.nested_prices (read : RadialComparison μ G R z)
    (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical))
    {i j u v ε : ℝ} (ip : 0 < i) (ij : i < j) (wide : 4*j < v) (vu : v < u) (ep : 0 < ε) :
    ∀ᶠ p : ℕ × ℕ in atTop, radialMass u i (R p.1) ≤ radialMass v j (R p.2) + ε := by
  filter_upwards [read.nested_roads ip ij wide vu ep] with p bound
  let A := placedRadial G R z u i p.1
  let B := placedRadial G R z v j p.2
  rw [← (placed_mass law R z u i p.1).2,← (placed_mass law R z v j p.2).2]
  rw [measureReal_sdiff' (placed_mass law R z v j p.2).1] at bound
  exact (measureReal_mono (show A ⊆ A ∪ B from subset_union_left)).trans
    ((sub_le_iff_le_add.mp bound).trans_eq (add_comm ..))

theorem nested_roads (charts : DomainCharts) (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical))
    (inf : Tendsto R atTop atTop) (read : RoadReads μ G R z)
    {i j u v ε : ℝ} (ip : 0 < i) (ij : i < j) (wide : 4*j < v) (vu : v < u) (ep : 0 < ε) :
    ∀ᶠ p : ℕ × ℕ in atTop,
      μ.real (placedRadial G R z u i p.1 \ placedRadial G R z v j p.2) ≤ ε :=
  (comparison_of_roads charts law inf read).nested_roads ip ij wide vu ep

theorem nested_prices (charts : DomainCharts) (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical))
    (inf : Tendsto R atTop atTop) (read : RoadReads μ G R z)
    {i j u v ε : ℝ} (ip : 0 < i) (ij : i < j) (wide : 4*j < v) (vu : v < u) (ep : 0 < ε) :
    ∀ᶠ p : ℕ × ℕ in atTop, radialMass u i (R p.1) ≤ radialMass v j (R p.2) + ε :=
  (comparison_of_roads charts law inf read).nested_prices law ip ij wide vu ep

#print axioms nested_roads
#print axioms nested_prices
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Rim
