import KiwiLean.S0003.AtlasRiemann
import KiwiLean.S0003.AtlasMass

/-! The retained sites can omit a vanishing fraction of the full atlas
grid. In particular the full grid may include all halo labels. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory Arrangement
open scoped Topology

variable {ι J α Ω : Type*} [Fintype J] [LinearOrder α] [MeasurableSpace Ω]
  {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ} {d : ℕ} {A c x ζ : ℝ}
  {U : J → Set (Coord d)} {B : J → Coord d → Chart d}
  {S : ι → J → Finset (Label d)} {L : ℝ}

theorem atlas_grid_mass (hd : 3 ≤ d) (ha : 0 < A) (hr : Tendsto r l (𝓝[>] 0)) (cp : 0 < c)
    (regions : ∀ j, ChartRegion (U j) (B j))
    (boundary : ∀ j, volume (frontier (U j)) = 0)
    (halo : ∀ᶠ i in l, ∀ j, Halo (U j) (pitch d A (r i) x c) L (S i j))
    (ζ : ℝ) :
    Tendsto (fun i => exp (-corrected d A (r i) x ζ) *
      siteSum B c (pitch d A (r i) x c) (S i)) l (𝓝 (clusterMean U B A x ζ c)) := by
  have pos : 0 < d := by omega
  unfold clusterMean
  apply weighted_atlas_limit hd cp regions boundary (pitch_limit pos hr A x cp) halo
  have H := (scale_limit pos ha hr x ζ c).mul_const (c^d)
  rw [div_mul_cancel₀ _ (pow_ne_zero _ cp.ne')] at H
  exact H.congr fun _ => by ring

variable {E : ι → Experiment α Ω} {G : ι → Mesh α} {g : ι → α → ℝ}

omit [l.IsCountablyGenerated] in
theorem retained_mass {m : ℝ} (full : Tendsto (fun i =>
      (E i).cap * ∑ j ∈ (G i).sites, g i j) l (𝓝 m))
    (sub : ∀ᶠ i in l, (E i).grid.sites ⊆ (G i).sites)
    (bounds : ∀ᶠ i in l, ∀ j ∈ (G i).sites, g i j ∈ Icc (0:ℝ) 1)
    (factor : ∀ᶠ i in l, ∀ j ∈ (E i).grid.sites, (E i).weight j = (E i).cap * g i j)
    (small : Tendsto (fun i => (((G i).sites \ (E i).grid.sites).card:ℝ)*(E i).cap) l (𝓝 0)) :
    Tendsto (fun i => (E i).mass) l (𝓝 m) := by
  have low := full.sub small
  rw [sub_zero] at low
  have H : ∀ᶠ i in l, (E i).cap * (∑ j ∈ (G i).sites, g i j) -
      (((G i).sites \ (E i).grid.sites).card:ℝ)*(E i).cap ≤ (E i).mass ∧
      (E i).mass ≤ (E i).cap * ∑ j ∈ (G i).sites, g i j := by
    filter_upwards [sub,bounds,factor] with i hi hb hf
    let T := (G i).sites \ (E i).grid.sites
    have B : (E i).cap * (∑ j ∈ (G i).sites, g i j) =
        (∑ j ∈ T, (E i).cap * g i j) + (E i).mass := by
      rw [Finset.mul_sum, ← Finset.sum_sdiff hi]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun j hj => (hf j hj).symm)
    have D : (∑ j ∈ T, (E i).cap * g i j) ≤ (T.card:ℝ) * (E i).cap := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j hj => mul_le_of_le_one_right (E i).cap_nn
        (hb j (Finset.mem_sdiff.mp hj).1).2
    rw [B]
    refine ⟨sub_le_iff_le_add.mpr (by rw [add_comm]; exact add_le_add le_rfl D),?_⟩
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j hj =>
      mul_nonneg (E i).cap_nn (hb j (Finset.mem_sdiff.mp hj).1).1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low full
    (H.mono fun _ h => h.1) (H.mono fun _ h => h.2)

end KiwiLean.S0003
