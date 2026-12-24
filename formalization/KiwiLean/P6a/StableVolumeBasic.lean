module

public import KiwiLean.P6a.StableGridBasic
public import KiwiLean.P6a.GridVolume

/-! Jordan volume of the stable-set polytope, via inner and outer mesh cubes. -/
@[expose] public section
namespace KiwiLean.P6a
open Filter Finset
open scoped Topology
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Divide all independent-set weights by d and round coordinates down. -/
theorem stableGrid_cover (G : SimpleGraph V) :
    Mesh.Cover (Fintype.card V) (fun k => (stableGrid G k).card) := by
  intro j k d hd hk
  apply Mesh.cover_count hd
  intro z hz
  have hs := (mem_stableGrid.mp hz).smul (show 0 ≤ (d : ℝ)⁻¹ by positivity)
  apply mem_stableGrid.mpr
  refine hs.mono ?_ (fun i => ?_)
  · rw [inv_mul_le_iff₀ (by positivity)]
    exact_mod_cast hk
  · rw [mul_comm, ← div_eq_mul_inv]
    exact Nat.cast_div_le

/-- Volume of the convex hull of stable-set indicators. -/
def stableVolume (G : SimpleGraph V) : ℝ :=
  limUnder atTop (fun k : ℕ => ((stableGrid G k).card : ℝ) / (k:ℝ)^(Fintype.card V))

theorem stableVolume_limit (G : SimpleGraph V) :
    Tendsto (fun k : ℕ => ((stableGrid G k).card : ℝ) / (k:ℝ)^(Fintype.card V)) atTop
      (𝓝 (stableVolume G)) := by
  have h := Mesh.tendsto_inf (stableGrid_cover G)
  rw [stableVolume, h.limUnder_eq]
  exact h

theorem stableVolume_nonneg (G : SimpleGraph V) : 0 ≤ stableVolume G :=
  ge_of_tendsto (stableVolume_limit G) (Eventually.of_forall fun _ => by positivity)

theorem stableVolume_le_gridVolume (G : SimpleGraph V) : stableVolume G ≤ gridVolume G :=
  le_of_tendsto_of_tendsto (stableVolume_limit G) (gridVolume_limit G)
    (Eventually.of_forall fun k => div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card (stableGrid_subset_grid G k))) (by positivity))

theorem StableLower.le_volume {G : SimpleGraph V} {a : ℝ} (ha : StableLower G a) :
    a ≤ stableVolume G := by
  obtain ⟨L,hL⟩ := ha
  apply ge_of_tendsto (Mesh.shift (stableVolume_limit G) L)
  filter_upwards [eventually_gt_atTop 0] with k hk
  exact (le_div_iff₀ (by positivity)).mpr (hL k)

/-- Lower corners of mesh cubes contained in the stable-set polytope. -/
def stableInner (G : SimpleGraph V) (k : ℕ) : Finset (V → ℕ) := by
  classical
  exact (stableGrid G k).filter (fun z => (fun i => z i + 1) ∈ stableGrid G k)

/-- Adding one unit of weight to each singleton moves all coordinates up by one. -/
theorem stableGrid_sub_inner (G : SimpleGraph V) {k : ℕ} (hk : Fintype.card V ≤ k) :
    stableGrid G (k-Fintype.card V) ⊆ stableInner G k := by
  classical
  intro z hz
  refine mem_filter.mpr ⟨stableGrid_mono G (Nat.sub_le _ _) hz,mem_stableGrid.mpr ?_⟩
  have h := (mem_stableGrid.mp hz).add (StableHull.ones G)
  rw [← Nat.cast_add, Nat.sub_add_cancel hk] at h
  simpa only [Nat.cast_add_one] using h

/-- Inner and outer mesh counts give the same volume. -/
theorem stableInner_limit (G : SimpleGraph V) :
    Tendsto (fun k : ℕ => ((stableInner G k).card : ℝ) / (k:ℝ)^(Fintype.card V)) atTop
      (𝓝 (stableVolume G)) :=
  Mesh.inner_limit (stableVolume_limit G)
    (fun _ hk => card_le_card (stableGrid_sub_inner G hk))
    (fun _ => card_le_card (filter_subset _ _))

end
end KiwiLean.P6a
