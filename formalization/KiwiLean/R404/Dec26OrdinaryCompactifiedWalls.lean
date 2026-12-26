import Mathlib.Topology.MetricSpace.Thickening

/-! A true compact physical wall has uniformly comparable neighbourhoods
in the plane and in any compatible compactification. In particular a
selected contour approaching its wall in Schramm's spherical curve
metric cannot hide a macroscopic Euclidean excursion by running far
away. The minimizers of the two metrics are NOT identified. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryWall
open Set Filter Metric Topology
open scoped Topology
variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

theorem pull_tube {e : X → Y} (he : Topology.IsInducing e) {K : Set X} (kc : IsCompact K)
    {ε : ℝ} (pos : 0 < ε) : ∃ δ > 0, e ⁻¹' thickening δ (e '' K) ⊆ thickening ε K := by
  obtain ⟨O,op,eq⟩ := he.isOpen_iff.mp (isOpen_thickening : IsOpen (thickening ε K))
  have sub : e '' K ⊆ O := by
    rintro _ ⟨x,hx,rfl⟩
    change x ∈ e ⁻¹' O
    rw [eq]
    exact self_subset_thickening pos K hx
  obtain ⟨δ,dp,near⟩ := (kc.image he.continuous).exists_thickening_subset_open op sub
  exact ⟨δ,dp,by rw [←eq]; exact preimage_mono near⟩

/-- Only one-sided (possibly reparametrized) correspondence in the
compactified metric is needed, and no uniform bound on the selected
discrete domains is needed. -/
theorem directed_from_compactification {e : X → Y} (he : Topology.IsInducing e)
    {K : Set X} (kc : IsCompact K) (B : ℕ → Set X)
    (close : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ b ∈ B n, ∃ k ∈ K, dist (e b) (e k) < δ) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ b ∈ B n, ∃ k ∈ K, dist b k < ε := by
  intro ε hp
  obtain ⟨δ,dp,tube⟩ := pull_tube he kc hp
  filter_upwards [close δ dp] with n H b hb
  obtain ⟨k,hk,near⟩ := H b hb
  exact mem_thickening_iff.mp (tube (show e b ∈ thickening δ (e '' K) from
    mem_thickening_iff.mpr ⟨e k,mem_image_of_mem e hk,near⟩))

#print axioms directed_from_compactification
end KiwiLean.R404.OrdinaryWall
end

