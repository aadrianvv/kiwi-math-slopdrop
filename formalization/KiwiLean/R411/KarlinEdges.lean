import KiwiLean.R411.KarlinAllCaps
import KiwiLean.R411.EdgeStationary

/-! # The endpoint identity including derivative orders one and two -/

namespace KiwiLean.R411
open Set Spline

variable {n k : ℕ} {τ L : ℝ}

theorem endpoint_edges (hn : 256 ≤ n) (hk : k = 1 ∨ k = 2) (hL : 2 ≤ L) :
    EndpointDominates n k L := by
  intro F hf
  obtain ⟨G,d,hg,hd,hp,hbound⟩ := left_peak (k := k) (by omega) (by linarith) hf
  rcases hd.1.eq_or_lt with h|h
  · exact ⟨G,hg,by rwa [←h] at hbound⟩
  have hz := peak_stationary (by omega) hg ⟨h,by linarith [hd.2]⟩ hp
  have hs := edge_stationary hn hk hL hg ⟨h,hd.2⟩ hz
  obtain ⟨f,hf',test⟩ := edge_test hn hk
  have hn' : 0 < n := by omega
  have hD : 0 < D n k := by unfold D; positivity
  have hh := (div_lt_div_iff_of_pos_right hD).mp (hs.trans_lt test)
  exact ⟨f,hf'.restrict L,fun x hx => (hbound x hx).trans hh.le⟩

theorem karlin_edges (hn : 256 ≤ n) (hk : k = 1 ∨ k = 2) (hτ : 0 ≤ τ) : Karlin n k τ := by
  rcases le_total (sigma n) τ with h|h
  · obtain ⟨s,hs,he⟩ := stretch_exists (by omega) h
    exact karlin_of_dominates (by omega) hs he (endpoint_edges hn hk (by linarith))
  apply karlin_of_prev (by omega) hτ h
  intro F d hF hd hz
  have hs := edge_stationary hn hk (by norm_num : (2:ℝ) ≤ 2) (hF.mono h)
    ⟨hd.1,by linarith [hd.2]⟩ hz
  have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
  have hk' : (k:ℝ) ≤ 2 := by exact_mod_cast (show k ≤ 2 by omega)
  have hn0 : 0 < n := by omega
  have hD : 0 < D n k := by unfold D; positivity
  apply (div_le_div_iff_of_pos_right hD).mp
  refine hs.trans (le_trans ?_ (prev_floor (by omega) (by omega)))
  rw [Nat.cast_sub (by omega : k ≤ n),le_div_iff₀ (by positivity)]
  linarith

theorem karlin_through_n_minus_four (hk : 1 ≤ k) (hr : k+4 ≤ n)
    (range : 256 ≤ n ∨ (50 ≤ k ∧ 50 ≤ n-k)) (hτ : 0 ≤ τ) :
    IsGreatest (pointSup n k τ '' Icc (-1:ℝ) 1) (pointSup n k τ 1) ∧
      pointSup n k τ 1 = pointSup n k τ (-1) := by
  by_cases he : k = 1 ∨ k = 2
  · exact karlin_edges (by omega) he hτ
  exact karlin_all_caps (by omega) hr range hτ

#print axioms karlin_edges
#print axioms karlin_through_n_minus_four
end KiwiLean.R411
