import KiwiLean.R411.QuarterDecay
import KiwiLean.R411.QuarterNear
import KiwiLean.R411.QuarterCollar
import KiwiLean.R411.KarlinNarrow
import KiwiLean.R411.KarlinAllOrders

/-! # Karlin's endpoint identity for all k ≤ n/4 when n ≥ 100 -/
namespace KiwiLean.R411
open Central NearLarge Set
open Spline (sigma D)
variable {n k : ℕ} {L d τ : ℝ} {F : ℝ → ℝ}

namespace Quarter

theorem stationary_decay (hn : 100 ≤ n) (hk : 31 ≤ k) (hu : 4*k ≤ n) (hL : 2 ≤ L)
    (hd0 : NearMiddle.d n k ≤ d) (hd' : d ≤ L/2) (hF : IntervalAdmissible n 0 L F)
    (hstat : iteratedDeriv (k+1) F d = 0) :
    |iteratedDeriv k F d| / D n k ≤ 0.2 * Real.exp (-0.09*k) := by
  have hn0 : 0 < n := by omega
  have hk0 : 0 < k := by omega
  have hd : 0 < d := lt_of_lt_of_le (by unfold NearMiddle.d; positivity) hd0
  let c := max 0 (d-1)
  let t := scale n k * min d 1
  have hkn : k+1 < n := by omega
  have hkn' : k < n := by omega
  have hb := scale_pos hkn'
  have hc : 0 ≤ c := le_max_left _ _
  have hb' : c+2 ≤ L := by
    unfold c
    rw [← le_sub_iff_add_le]
    exact max_le (by linarith) (by linarith)
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ scale n k := mul_le_of_le_one_right hb.le (min_le_right _ _)
  have he : c+t/scale n k = d := by
    unfold c t
    rw [mul_div_cancel_left₀ _ hb.ne']
    rcases le_total d 1 with h|h
    · rw [min_eq_left h,max_eq_left (by linarith),zero_add]
    · rw [min_eq_right h,max_eq_right (by linarith),sub_add_cancel]
  have hD : 0 < D n k := by unfold D; positivity
  rw [←abs_of_pos hD,←abs_div,←he,←sectionJet]
  obtain ⟨u,i,grid,hm,hq⟩ := chebyshev_nodes hkn
  rcases lt_or_ge t (u i) with h|h
  · have hnode := sectionJet_nodes hkn' (nodal_comparison hkn') hF hc hb'
    have hvalues (j) : |sectionJet n k F c (u j)| ≤ |normalizedV n k (u j)| :=
      hnode.2 _ ⟨(grid.pos j).le,grid.upper j⟩ (by rw [←hq,node_Q_zero grid.pos])
    have interp := (nodal_interpolation hkn grid hm hq
      (sectionJet_smooth hkn' hF.1 c) (sectionJet_lip hkn' hF hc hb') hvalues).1
    have least (j) : u i ≤ u j := by
      rcases eq_or_ne j i with rfl|hne
      · exact le_rfl
      exact (grid.first j hne).le
    have data : Nodes.NearData n k u i (sectionJet n k F c) t :=
      ⟨ht,h,least,grid.upper,grid.mean,grid.equation 0,
        sectionJet_stationary hkn hF.1 he hstat,interp t ht h⟩
    have hw : NearMiddle.d n k ≤ 1 := by
      have hh : (k:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hkn'.le)
      unfold NearMiddle.d
      nlinarith [show 0 ≤ (k:ℝ)/n by positivity]
    have low : NearMiddle.t₀ n k ≤ t :=
      mul_le_mul_of_nonneg_left (le_min hd0 hw) hb.le
    exact (data.middle (by omega) low).trans (near_cost hk hu (low.trans_lt h))
  exact central_decay hn hk hu grid hq hF hc hb' ⟨h,ht'⟩

theorem endpoint_decay (hn : 100 ≤ n) (hl : 31 ≤ k) (hm : k ≤ 49) (hu : 4*k ≤ n)
    (hL : 2 ≤ L) : EndpointDominates n k L := by
  intro F hf
  obtain ⟨G,d,hg,hd,hp,hbound⟩ := left_peak (k := k) (by omega) (by linarith) hf
  rcases hd.1.eq_or_lt with h|h
  · exact ⟨G,hg,by rwa [←h] at hbound⟩
  rcases le_total d (NearMiddle.d n k) with hc|hc
  · obtain ⟨H,hh,hH⟩ := close hn hl (by omega) hL hg ⟨h,hc⟩
    exact ⟨H,hh,fun x hx => (hbound x hx).trans hH.le⟩
  have hz := peak_stationary (by omega) hg ⟨h,by linarith [hd.2]⟩ hp
  have low := stationary_decay hn hl hu hL hc hd.2 hg hz
  obtain ⟨f,hf',ht⟩ := test_decay hn hl hm hu
  have hD : 0 < D n k := by unfold D; positivity
  have hh := (div_lt_div_iff_of_pos_right hD).mp (low.trans_lt ht)
  exact ⟨f,hf'.restrict L,fun x hx => (hbound x hx).trans hh.le⟩

end Quarter

theorem karlin_first_quarter (hn : 100 ≤ n) (hl : 1 ≤ k) (hu : 4*k ≤ n) (hτ : 0 ≤ τ) :
    IsGreatest (pointSup n k τ '' Icc (-1:ℝ) 1) (pointSup n k τ 1) ∧
      pointSup n k τ 1 = pointSup n k τ (-1) := by
  by_cases hk : k ≤ 30
  · exact karlin_first_thirty hn hl hk hu hτ
  by_cases hk' : 50 ≤ k
  · exact karlin_all_orders hl (by omega) (by omega) hτ
  rcases le_total (sigma n) τ with h|h
  · obtain ⟨s,hs,he⟩ := stretch_exists (by omega) h
    exact karlin_of_dominates (by omega) hs he
      (Quarter.endpoint_decay hn (by omega) (by omega) hu (by linarith))
  exact Quarter.below_cap hn (by omega) hu hτ h

#print axioms karlin_first_quarter
end KiwiLean.R411
