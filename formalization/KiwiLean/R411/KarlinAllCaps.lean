import KiwiLean.R411.KarlinLarge
import KiwiLean.R411.KarlinLowCaps
import KiwiLean.R411.CapGrid
import KiwiLean.R411.CapInterpolation

/-! # Karlin's endpoint identity for every nonnegative cap

When the cap is below the Chebyshev value, two polynomial witnesses
suffice. At higher caps we use the half-line tests and the initial
interval comparison.
-/
namespace KiwiLean.R411
open Central NearLarge Spline Set

variable {n k : ℕ} {τ : ℝ}

theorem stationary_cap_high (hk : 38 ≤ k) (hr : 4 ≤ n-k)
    (range : 256 ≤ n ∨ (50 ≤ k ∧ 50 ≤ n-k)) (hl : 0 ≤ τ) (hu : τ ≤ sigma n) :
    StationaryCap n k τ := by
  intro F d hF hd hz
  have hn : 100 ≤ n := by omega
  have hn' : 0 < n := by omega
  have hkn : k+1 < n := by omega
  have hk' : k < n := by omega
  have hf : IntervalAdmissible n 0 2 F := hF.mono hu
  have hb := scale_pos hk'
  have hv := capRatio_pos hn hk' τ
  let t := scale n k * d
  have ht := mul_pos hb hd.1
  have ht' : t ≤ scale n k := mul_le_of_le_one_right hb.le hd.2
  have he : 0+t/scale n k = d := by unfold t; rw [zero_add,mul_div_cancel_left₀ _ hb.ne']
  obtain ⟨G,hG,test⟩ := cap_witness hkn hl hu
  have hD : 0 < D n k := by unfold D; positivity
  refine ⟨G,hG,(div_le_div_iff_of_pos_right hD).mp (le_trans ?_ test)⟩
  rw [←abs_of_pos hD,←abs_div,←he,←sectionJet]
  obtain ⟨u,i,grid,inc,hq⟩ := chebyshev_nodes hkn
  rcases lt_or_ge t (u i) with h|h
  · have hs := sectionJet_stationary hkn hf.1 he hz
    exact (near_cap hkn hr hv grid inc hq (capRatio_bound n k τ) hu hF ht h hs).trans
      (near_cap_cost hn hk hr τ)
  have hnode := sectionJet_nodes (c := 0) hk' (nodal_comparison hk') hf le_rfl (by norm_num)
  have nodes (j) : |sectionJet n k F 0 (u j)| ≤ |normalizedV n k (u j)| :=
    hnode.2 _ ⟨(grid.pos j).le,grid.upper j⟩ (by rw [←hq,node_Q_zero grid.pos])
  have interp := (nodal_interpolation hkn grid inc hq (sectionJet_smooth hk' hf.1 0)
    (sectionJet_lip hk' hf le_rfl (by norm_num)) nodes).2 hnode.1 t ht (by linarith)
  exact (central_grid (n := n) (k := k) (by omega) hr grid.pos grid.upper i grid.first
    grid.equation ⟨h,ht'⟩ interp).trans ((bound_prev hk hr range).trans (le_max_left _ _))

theorem karlin_all_caps (hk : 3 ≤ k) (hr : k+4 ≤ n)
    (range : 256 ≤ n ∨ (50 ≤ k ∧ 50 ≤ n-k)) (hτ : 0 ≤ τ) :
    IsGreatest (pointSup n k τ '' Icc (-1:ℝ) 1) (pointSup n k τ 1) ∧
      pointSup n k τ 1 = pointSup n k τ (-1) := by
  rcases le_total (sigma n) τ with h|h
  · exact karlin_large hk hr range h
  rcases le_or_gt k 37 with hu|hu
  · exact karlin_low_all (by omega) hk hu hτ
  exact karlin_of_cap (by omega) hτ h (stationary_cap_high hu (by omega) range hτ h)

#print axioms stationary_cap_high
#print axioms karlin_all_caps
end KiwiLean.R411
