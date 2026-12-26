import KiwiLean.S0003.VacancyTests
import KiwiLean.S0003.AtlasGridMass

/-! From raw atlas vacancies to a sparse survey at one resolution.
The retained site set may discard labels at chart boundaries or
near the starting point. Only their number and a singleton upper
estimate enter the proof. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory Arrangement
open scoped Topology

variable {ι J α Ω : Type*} [Fintype J] [LinearOrder α] [MeasurableSpace Ω]
  {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ} {d : ℕ} {a c x ζ : ℝ}
  {U : J → Set (Coord d)} {B : J → Coord d → Chart d}
  {P : ι → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
  {G : ι → Mesh α} {A : ι → α → Set Ω}

structure AtlasSample (P : ι → Measure Ω) (G : ι → Mesh α) (A : ι → α → Set Ω)
    (U : J → Set (Coord d)) (B : J → Coord d → Chart d) (r : ι → ℝ)
    (a x ζ c : ℝ) (l : Filter ι) where
  E : ι → Experiment α Ω
  D : ι → α → Chart d
  S : ι → J → Finset (Label d)
  T : Finset (Label d) → ι → α → Finset α
  tests : VacancyTests E P G A D T c l
  halo : ∃ L, ∀ᶠ i in l, ∀ j, Halo (U j) (pitch d a (r i) x c) L (S i j)
  labels : ∀ᶠ i in l, (∑ j ∈ (G i).sites, representativeChance c (D i j)) =
    siteSum B c (pitch d a (r i) x c) (S i)
  survey : ∀ᶠ i in l, (E i).law = P i ∧ (E i).Survey (G i) (A i)
  scale : ∀ᶠ i in l, (E i).cap = exp (-corrected d a (r i) x ζ)
  factor : ∀ᶠ i in l, ∀ j ∈ (E i).grid.sites,
    (E i).weight j = (E i).cap * representativeChance c (D i j)
  total : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l, ((E i).grid.sites.card:ℝ)*(E i).cap ≤ C
  degree : ∃ D' p : ℝ, ∀ᶠ i in l, (E i).degree ≤ D' * corrected d a (r i) x ζ ^ p
  small : Tendsto (fun i => (((G i).sites \ (E i).grid.sites).card:ℝ)*(E i).cap) l (𝓝 0)
  single : ∃ K : ℝ, ∀ᶠ i in l, ∀ j ∈ (G i).sites \ (E i).grid.sites,
    (P i).real (A i j) ≤ (E i).cap * K
  near : ∀ k : ℕ, ∃ b C : ℝ, 0 < b ∧ 0 ≤ C ∧
    ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k, ∀ j ∈ (E i).grid.fringe s,
      (G i).Apart (insert j s) →
      (P i).real (joint (A i) (insert j s)) ≤
        (E i).cap^k * (C * exp (-b * corrected d a (r i) x ζ))

theorem AtlasSample.surveyed (h : AtlasSample P G A U B r a x ζ c l)
    (hd : 3 ≤ d) (ha : 0 < a) (hr : Tendsto r l (𝓝[>] 0)) (cp : 0 < c)
    (regions : ∀ j, ChartRegion (U j) (B j))
    (boundary : ∀ j, volume (frontier (U j)) = 0) :
    Surveyed P G A l (clusterMean U B a x ζ c) := by
  obtain ⟨_,halo⟩ := h.halo
  obtain ⟨_,_,size⟩ := h.degree
  obtain ⟨_,single⟩ := h.single
  have pos : ∀ᶠ i in l, 0 < (h.E i).cap := by
    filter_upwards [h.scale] with i hi
    rw [hi]
    exact exp_pos _
  refine surveyed_of_estimates (corrected_large (by omega : 0 < d) hr a x ζ)
    h.scale size ?_ h.total h.survey h.factor (h.tests.separated hd cp pos)
    h.near h.small single
  refine retained_mass ?_ (h.survey.mono fun _ hs => hs.2.subset)
    (Eventually.of_forall fun i j _ => (test_mem hd c ∅ (h.D i j)).2) h.factor h.small
  refine (atlas_grid_mass hd ha hr cp regions boundary halo ζ).congr' ?_
  filter_upwards [h.scale,h.labels] with i hi hj
  rw [hi,hj]

#print axioms AtlasSample.surveyed
end KiwiLean.S0003
