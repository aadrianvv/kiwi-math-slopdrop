import KiwiLean.R404.Dec24ShapeLiteralRecords
import KiwiLean.R404.TriangularReservoirGrid

/-! R404 / K1613, §4. On every literal selected grid, all integer radial
layers at or beyond the grid scale are visible. Restricting to reaching
such a layer changes neither the independent interior bits nor the
Fourier contraction rate. Neither a conditional-radius tail nor
independence between the radius and the volume is assumed. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Function
open scoped ENNReal Classical ProbabilityTheory BigOperators
namespace KiwiLean.R404.Triangular

theorem gridContourGeometry_outer_layers {r t s : ℕ} [Fact (0 < t)] (hr : 0 < r)
    (hrs : r ≤ s) (k : GridMode r t) {z : Site} (hz : siteRadius z = s) :
    z ∈ (gridContourGeometry hr k).exterior := by
  intro i hi
  have hs := (gridPickedCandidate k i).inside_subset_box hi
  have hh := ((gridPickedBox k i).property z hs).2
  omega

namespace ReservoirGeometry
variable {ι : Type*} (G : ReservoirGeometry ι)

theorem radius_restriction_stable {E : Set Config} (hs : G.stableOutside E)
    (hop : ∀ ω ∈ E, G.BoundariesOpen ω) {s : ℕ} (sp : 0 < s)
    (visible : ∀ z, siteRadius z = s → z ∈ G.exterior) :
    G.stableOutside (E ∩ {ω | (s : ℝ≥0∞) ≤ clusterRadius ω}) := by
  intro ω h ω' he
  have h' := hs ω h.1 ω' he
  refine ⟨h',?_⟩
  apply (G.le_clusterRadius_iff_exterior_layer (hop ω' h') sp visible).mpr
  rw [← G.exteriorSites_eq_of_agrees he]
  exact (G.le_clusterRadius_iff_exterior_layer (hop ω h.1) sp visible).mp h.2

theorem restricted_radius_phase (p : Set.Icc (0:ℝ) 1) {E : Set Config} (hE : MeasurableSet E)
    (hs : G.stableOutside E) (hop : ∀ ω ∈ E, G.BoundariesOpen ω)
    (finite : ∀ ω ∈ E, (originCluster ω).Finite)
    {s : ℕ} (sp : 0 < s) (visible : ∀ z, siteRadius z = s → z ∈ G.exterior)
    (A : Finset ι) (active : ∀ ω ∈ E, ∀ i ∈ A, G.Attached ω i)
    (bf : ∀ i ∈ A, (G.interior i).Finite)
    (θ : ℝ) {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (gap : ∀ i ∈ A, ‖∫ z, latticePhase θ (G.wiredMass i z) ∂G.interiorLaw i p‖ ≤ a) :
    ‖∫ ω in E ∩ {ω | (s : ℝ≥0∞) ≤ clusterRadius ω},
        latticePhase θ (clusterVolume ω).toNat ∂siteLaw p‖
      ≤ (siteLaw p).real (E ∩ {ω | (s : ℝ≥0∞) ≤ clusterRadius ω}) * a^A.card := by
  let S := E ∩ {ω | (s : ℝ≥0∞) ≤ clusterRadius ω}
  let x : Fin 0 → Site := Fin.elim0
  have j : jointOrigin x = univ := by ext ω; simp [jointOrigin]
  have hS : MeasurableSet S := hE.inter (measurableSet_le measurable_const measurable_clusterRadius)
  simpa only [j,inter_univ,Nat.sub_zero] using G.marked_tuple_phase_bound p hS
    (G.radius_restriction_stable hs hop sp visible) (fun ω hw => hop ω hw.1)
    (fun ω hw => finite ω hw.1) A (fun ω hw => active ω hw.1) bf x θ a0 a1 gap

#print axioms restricted_radius_phase
end ReservoirGeometry
#print axioms gridContourGeometry_outer_layers
end KiwiLean.R404.Triangular
