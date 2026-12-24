import KiwiLean.R411.KarlinHalf
import KiwiLean.R411.BackwardCollar
import KiwiLean.R411.BackwardReference
import KiwiLean.R411.BackwardComparisons

/-! # The uniform comparison when n ≥ 100 and n−k ≥ 26 -/
namespace KiwiLean.R411
open Central NearLarge Set Middle
open Spline (sigma D)
variable {n k : ℕ} {L d τ B : ℝ} {F : ℝ → ℝ}

namespace Backward

def NearEstimate (n k : ℕ) (B : ℝ) :=
  ∀ {u : Fin (n-k-1) → ℝ} {i : Fin (n-k-1)} {Y : ℝ → ℝ} {t : ℝ},
    Nodes.NearData n k u i Y t → scale n k * radius n k ≤ t → |Y t| ≤ B

theorem stationary (hn : 100 ≤ n) (hk : n ≤ 2*k) (hr : 4 ≤ n-k) (hL : 2 ≤ L)
    (hd0 : radius n k ≤ d) (hB : Central.bound n k ≤ B) (hN : NearEstimate n k B)
    (hd' : d ≤ L/2) (hF : IntervalAdmissible n 0 L F)
    (hstat : iteratedDeriv (k+1) F d = 0) : |iteratedDeriv k F d| / D n k ≤ B := by
  have hd : 0 < d := lt_of_lt_of_le (by
    have hn' : 0 < n := by omega
    have hk' : 0 < k := by omega
    unfold radius
    positivity) hd0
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
  have hnode := sectionJet_nodes hkn' (nodal_comparison hkn') hF hc hb'
  have hvalues (j) : |sectionJet n k F c (u j)| ≤ |normalizedV n k (u j)| :=
    hnode.2 _ ⟨(grid.pos j).le,grid.upper j⟩ (by rw [←hq,node_Q_zero grid.pos])
  have interp := nodal_interpolation hkn grid hm hq
    (sectionJet_smooth hkn' hF.1 c) (sectionJet_lip hkn' hF hc hb') hvalues
  rcases lt_or_ge t (u i) with h|h
  · have hs := sectionJet_stationary hkn hF.1 he hstat
    have least (j) : u i ≤ u j := by
      rcases eq_or_ne j i with rfl|hne
      · exact le_rfl
      exact (grid.first j hne).le
    have data : Nodes.NearData n k u i (sectionJet n k F c) t :=
      ⟨ht,h,least,grid.upper,grid.mean,grid.equation 0,
        hs,interp.1 t ht h⟩
    have hw : radius n k ≤ 1 := by
      have hh : (k:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hkn'.le)
      unfold radius
      nlinarith [show 0 ≤ (k:ℝ)/n by positivity]
    exact hN data (mul_le_mul_of_nonneg_left (le_min hd0 hw) hb.le)
  have hi := interp.2 hnode.1 t ht (by linarith)
  exact (central_grid (n := n) (k := k) (by omega) hr grid.pos grid.upper i grid.first
    grid.equation ⟨h,ht'⟩ hi).trans hB

theorem endpoint (hn : 100 ≤ n) (hk : n ≤ 2*k) (hr : 4 ≤ n-k) (hL : 2 ≤ L)
    (hB : Central.bound n k ≤ B) (hN : NearEstimate n k B)
    (hw : ∃ f : ℝ → ℝ, Admissible n f ∧ B ≤ |iteratedDeriv k f 0| / D n k) :
    EndpointDominates n k L := by
  intro F hf
  obtain ⟨G,d,hg,hd,hp,hbound⟩ := left_peak (k := k) (by omega) (by linarith) hf
  rcases hd.1.eq_or_lt with h|h
  · exact ⟨G,hg,by rwa [←h] at hbound⟩
  rcases le_total d (radius n k) with hc|hc
  · obtain ⟨H,hh,hH⟩ := close hn (by omega) hr hL hg ⟨h,hc⟩
    exact ⟨H,hh,fun x hx => (hbound x hx).trans hH.le⟩
  have hz := peak_stationary (by omega) hg ⟨h,by linarith [hd.2]⟩ hp
  have low := stationary hn hk hr hL hc hB hN hd.2 hg hz
  obtain ⟨f,hf',ht⟩ := hw
  have hD : 0 < D n k := by unfold D; positivity
  have hh := (div_le_div_iff_of_pos_right hD).mp (low.trans ht)
  exact ⟨f,hf'.restrict L,fun x hx => (hbound x hx).trans hh⟩

theorem below_cap (hn : 100 ≤ n) (hk : n ≤ 2*k) (hr : 4 ≤ n-k)
    (hp : Central.bound n k ≤ D (n-1) k / D n k)
    (hl : 0 ≤ τ) (hu : τ ≤ sigma n) : Karlin n k τ := by
  apply karlin_of_cap (by omega) hl hu
  intro F d hF hd hz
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
      (near_cap_cost hn (by omega) hr τ)
  have hnode := sectionJet_nodes (c := 0) hk' (nodal_comparison hk') hf le_rfl (by norm_num)
  have nodes (j) : |sectionJet n k F 0 (u j)| ≤ |normalizedV n k (u j)| :=
    hnode.2 _ ⟨(grid.pos j).le,grid.upper j⟩ (by rw [←hq,node_Q_zero grid.pos])
  have interp := (nodal_interpolation hkn grid inc hq (sectionJet_smooth hk' hf.1 0)
    (sectionJet_lip hk' hf le_rfl (by norm_num)) nodes).2 hnode.1 t ht (by linarith)
  exact (central_grid (n := n) (k := k) (by omega) hr grid.pos grid.upper i grid.first
    grid.equation ⟨h,ht'⟩ interp).trans (hp.trans (le_max_left _ _))

theorem near_estimate (hn : 100 ≤ n) (hk : n ≤ 2*k) (hr : 26 ≤ n-k) :
    NearEstimate n k (0.34*Real.exp (-0.11*H n k)) := by
  intro u i Y t data low
  have h : NearMiddle.t₀ n k ≤ t := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (scale_pos (show k < n by omega)).le) low
    unfold NearMiddle.d radius
    gcongr
    norm_num
  exact (data.middle (by omega) h).trans (near_cost hn hk hr (h.trans_lt data.near))

theorem prev (hn : 100 ≤ n) (hn' : n ≤ 255) (hk : n ≤ 2*k) (hr : 26 ≤ n-k) :
    Central.bound n k ≤ D (n-1) k / D n k := by
  have hn0 : 0 < n := by omega
  have hh := height hn hk hr
  have he : 8 ≤ Real.exp (0.11*H n k) := by
    refine le_trans ?_ (Real.exp_le_exp.mpr (show 2.8 ≤ 0.11*H n k by linarith))
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 5)
    norm_num [Finset.sum_range_succ,Nat.factorial]
  refine (central_cost hn hk hr).trans (le_trans (b := 0.045) ?_
    (le_trans ?_ (prev_floor hn (by omega))))
  · rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith
  rw [le_div_iff₀ (by positivity)]
  linarith [show (n:ℝ) ≤ 255 by exact_mod_cast hn',show (26:ℝ) ≤ ((n-k:ℕ):ℝ) by exact_mod_cast hr]

end Backward

theorem karlin_through_n_minus_twenty_six (hn : 100 ≤ n) (hl : 1 ≤ k)
    (hr : k+26 ≤ n) (hτ : 0 ≤ τ) :
    IsGreatest (pointSup n k τ '' Icc (-1:ℝ) 1) (pointSup n k τ 1) ∧
      pointSup n k τ 1 = pointSup n k τ (-1) := by
  by_cases hn' : 256 ≤ n
  · exact karlin_all_orders hl (by omega) (.inl hn') hτ
  rcases le_total (2*k) n with hu|hk
  · exact karlin_half hn hl hu hτ
  rcases le_total (sigma n) τ with ht|ht
  · obtain ⟨s,hs,he⟩ := stretch_exists (by omega) ht
    exact karlin_of_dominates (by omega) hs he
      (Backward.endpoint hn hk (by omega) (by linarith)
        (Backward.central_cost hn hk (by omega)) (Backward.near_estimate hn hk (by omega))
        (Backward.test hn hk (by omega)))
  exact Backward.below_cap hn hk (by omega) (Backward.prev hn (by omega) hk (by omega)) hτ ht

#print axioms karlin_through_n_minus_twenty_six
end KiwiLean.R411
