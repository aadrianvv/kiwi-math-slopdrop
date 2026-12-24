import KiwiLean.R411.KarlinFirstQuarter
import KiwiLean.R411.HalfFractional
import KiwiLean.R411.HalfComparisons

/-! # The uniform comparison for 26 ≤ k ≤ n/2 -/
namespace KiwiLean.R411
open Central NearLarge Set
open Spline (sigma D)
variable {n k : ℕ} {L d τ B : ℝ} {F : ℝ → ℝ}

namespace Half

theorem stationary_decay (hn : 100 ≤ n) (hk : 26 ≤ k) (hu : 2*k ≤ n) (hL : 2 ≤ L)
    (hd : 0 < d) (hd0 : NearMiddle.d n k ≤ d ∨ 0.1 ≤ B)
    (hB : 0.34*Real.exp (-0.083*k) ≤ B) (hd' : d ≤ L/2) (hF : IntervalAdmissible n 0 L F)
    (hstat : iteratedDeriv (k+1) F d = 0) :
    |iteratedDeriv k F d| / D n k ≤ B := by
  have hn0 : 0 < n := by omega
  have hk0 : 0 < k := by omega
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
    have hw : NearMiddle.d n k ≤ 1 := by
      have hh : (k:ℝ)/n ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hkn'.le)
      unfold NearMiddle.d
      nlinarith [show 0 ≤ (k:ℝ)/n by positivity]
    rcases hd0 with hd0|big
    · have low : NearMiddle.t₀ n k ≤ t :=
        mul_le_mul_of_nonneg_left (le_min hd0 hw) hb.le
      exact (data.middle (by omega) low).trans ((near_cost hn hk hu (low.trans_lt h)).trans
        ((mul_le_mul_of_nonneg_right (by norm_num) (Real.exp_pos _).le).trans hB))
    obtain ⟨P⟩ := data.expansion
    have hmean := data.before_mean
    have bp := data.lower.trans hmean
    have q := P.near_bound i data.least data.mean (by omega) (by positivity)
      (by exact_mod_cast (show 0 < n-k by omega)) (le_refl 0) data.lower.le data.lower hmean
      (fun j => data.near.trans_le (data.least j)) data.upper data.stationary
    rw [data.reciprocal,mul_zero,Real.exp_zero,mul_one,add_zero,sub_zero,div_self bp.ne',
      mul_zero,Real.exp_zero,one_mul] at q
    have hβ := beta_min (by omega : 25 ≤ k) (by omega : 4 ≤ n-k)
    have hr : 50 ≤ ((n-k:ℕ):ℝ) := by exact_mod_cast (show 50 ≤ n-k by omega)
    have hh : 36 ≤ ((n-k:ℕ):ℝ)*beta n k := by nlinarith
    have hv := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num) (by norm_num) hh
    refine q.trans ((add_le_add le_rfl ((min_le_left _ _).trans hv)).trans ?_)
    have hk' : (26:ℝ) ≤ k := by exact_mod_cast hk
    have hc' : 2/(2*(k:ℝ)+1) ≤ 0.04 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith only [hc',big]
  have hi := interp.2 hnode.1 t ht (by linarith)
  exact (central_grid (n := n) (k := k) (by omega) (by omega) grid.pos grid.upper i grid.first
    grid.equation ⟨h,ht'⟩ hi).trans ((central_cost hn hk hu).trans hB)

theorem endpoint_decay (hn : 100 ≤ n) (hl : 26 ≤ k) (hu : 2*k ≤ n)
    (hL : 2 ≤ L) : EndpointDominates n k L := by
  intro F hf
  obtain ⟨G,d,hg,hd,hp,hbound⟩ := left_peak (k := k) (by omega) (by linarith) hf
  rcases hd.1.eq_or_lt with h|h
  · exact ⟨G,hg,by rwa [←h] at hbound⟩
  rcases le_total d (NearMiddle.d n k) with hc|hc
  · obtain ⟨H,hh,hH⟩ := Quarter.close26 hn hl (by omega) hL hg ⟨h,hc⟩
    exact ⟨H,hh,fun x hx => (hbound x hx).trans hH.le⟩
  have hz := peak_stationary (by omega) hg ⟨h,by linarith [hd.2]⟩ hp
  have low := stationary_decay hn hl hu hL h (Or.inl hc) le_rfl hd.2 hg hz
  obtain ⟨f,hf',ht⟩ := test hn (by omega) hu
  have hD : 0 < D n k := by unfold D; positivity
  have hh := (div_le_div_iff_of_pos_right hD).mp (low.trans ht)
  exact ⟨f,hf'.restrict L,fun x hx => (hbound x hx).trans hh⟩

theorem below_cap (hn : 100 ≤ n) (hk : 26 ≤ k) (hu : 2*k ≤ n)
    (hτ : 0 ≤ τ) (h : τ ≤ sigma n) : Karlin n k τ := by
  apply karlin_of_prev (by omega) hτ h
  intro F d hF hd hz
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hk' : (26:ℝ) ≤ k := by exact_mod_cast hk
  have hu' : 2*(k:ℝ) ≤ n := by exact_mod_cast hu
  have ht : 0.34 * Real.exp (-0.083*k) ≤ 0.1 := by
    rw [neg_mul,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    nlinarith [Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ (0.083:ℝ)*k)]
  have hs := stationary_decay hn hk hu (by norm_num : (2:ℝ) ≤ 2) hd.1 (Or.inr le_rfl) ht
    (by linarith [hd.2]) (hF.mono h) hz
  have hD : 0 < D n k := by unfold D; positivity
  apply (div_le_div_iff_of_pos_right hD).mp
  refine hs.trans (le_trans ?_ (prev_floor (by omega) (by omega)))
  rw [Nat.cast_sub (by omega : k ≤ n),le_div_iff₀ (by positivity)]
  linarith

end Half

theorem karlin_half (hn : 100 ≤ n) (hl : 1 ≤ k) (hu : 2*k ≤ n)
    (hτ : 0 ≤ τ) :
    IsGreatest (pointSup n k τ '' Icc (-1:ℝ) 1) (pointSup n k τ 1) ∧
      pointSup n k τ 1 = pointSup n k τ (-1) := by
  rcases (show 4*k ≤ n ∨ 26 ≤ k by omega) with h|h
  · exact karlin_first_quarter hn hl h hτ
  rcases le_total (sigma n) τ with ht|ht
  · obtain ⟨s,hs,he⟩ := stretch_exists (by omega) ht
    exact karlin_of_dominates (by omega) hs he (Half.endpoint_decay hn h hu (by linarith))
  exact Half.below_cap hn h hu hτ ht

theorem karlin_through_n_minus_fifty (hn : 100 ≤ n) (hl : 1 ≤ k)
    (hu : k+50 ≤ n) (hτ : 0 ≤ τ) :
    IsGreatest (pointSup n k τ '' Icc (-1:ℝ) 1) (pointSup n k τ 1) ∧
      pointSup n k τ 1 = pointSup n k τ (-1) := by
  by_cases hk : 2*k ≤ n
  · exact karlin_half hn hl hk hτ
  exact karlin_all_orders hl (by omega) (by omega) hτ

#print axioms karlin_half
#print axioms karlin_through_n_minus_fifty
end KiwiLean.R411
