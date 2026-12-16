import KiwiLean.R398.PolygonTransfer

/-!
# Diameter coefficient with the literal grid in the paper

The direction parameter n counts opposite pairs, so the manuscript's
number of directions is 2n. Its grid with (2n)² cells per coordinate
refines the auxiliary n² grid fourfold. The refinement can only
increase the detected event and still lies below the diameter event.
-/

namespace KiwiLean.R398

open Filter MeasureTheory Real Set
open KiwiLean.R404.Triangular
open scoped ENNReal Topology
noncomputable section

theorem paperGrid_refines {n J : ℕ} {r : ℝ} (hr : 0 ≤ r) (i : Dir n) (ω : Config) :
    4 * gridCode n J r i ω ≤ gridCode n (4*J) r i ω := by
  let k := gridCode n J r i ω
  have cmp : k ≤ J := gridCode_le _ _ _ _ _
  rcases Nat.eq_zero_or_pos k with zero|pos
  · change 4*k ≤ _
    rw [zero,mul_zero]
    exact Nat.zero_le _
  have sub : ω ∈ projectHit n i (threshold r J k) :=
    (le_gridCode_iff hr i ω pos cmp).mp le_rfl
  have same : threshold r (4*J) (4*k) = threshold r J k := by
    unfold threshold
    push_cast
    rw [mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)]
  apply (le_gridCode_iff hr i ω (by omega : 0 < 4*k) (by omega : 4*k ≤ 4*J)).mpr
  rwa [same]

theorem paperGrid_subset {n : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    gridEvent n (n^2) r ⊆ gridEvent n ((2*n)^2) r := by
  rw [show (2*n)^2=4*n^2 by ring]
  rintro ω (⟨i,hi⟩|⟨i,hi⟩)
  · refine Or.inl ⟨i,le_antisymm (gridCode_le _ _ _ _ _) ?_⟩
    exact (congrArg (4 * ·) hi.symm).le.trans (paperGrid_refines hr i ω)
  refine Or.inr ⟨i,?_⟩
  have x := paperGrid_refines (J := n^2) hr i ω
  have y := paperGrid_refines (J := n^2) hr (opposite n i) ω
  omega

theorem paperGrid_limit {c d η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (arm : Arm.UniformPrefactor c η)
    (lim : Tendsto (fun n : ℕ => gridCoefficient (n^2) (polygonCoefficient c n)) atTop (𝓝 d)) :
    Tendsto (fun n : ℕ => gridCoefficient ((2*n)^2) (polygonCoefficient c n)) atTop (𝓝 d) := by
  obtain ⟨A,eq,_⟩ := polygonAsymptotic_of_uniformPrefactor hc hη arm
  obtain ⟨d',_,lim',diam,_⟩ := A.quantitative_diameter
  unfold PolygonAsymptotic.gridCoeff at lim'
  rw [eq] at lim'
  have same : d'=d := tendsto_nhds_unique lim' lim
  subst d'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    rw [← eq]
    apply le_of_tendsto_of_tendsto (A.grid_tendsto hn (by positivity : 0 < n^2))
      (A.grid_tendsto hn (by positivity : 0 < (2*n)^2))
    filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
    exact mul_le_mul_of_nonneg_left (measureReal_mono (paperGrid_subset hr))
      (Real.rpow_nonneg hr _)
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  rw [← eq]
  apply le_of_tendsto_of_tendsto (A.grid_tendsto hn (by positivity : 0 < (2*n)^2)) diam
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  exact mul_le_mul_of_nonneg_left
    (measureReal_mono (gridEvent_subset_diameterEvent (by positivity : 0 < (2*n)^2) hr))
    (Real.rpow_nonneg hr.le _)

end
end KiwiLean.R398
