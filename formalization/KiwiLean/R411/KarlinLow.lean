import KiwiLean.R411.NearLow
import KiwiLean.R411.NodeDilation
import KiwiLean.R411.KarlinReduction

/-! # Karlin's endpoint comparison for low derivative orders

The central estimate uses a dilated Chebyshev comparison, and the near
estimate uses stationarity with zero cutoff. Consequently, in this range
all positive distances can be handled by the same half-line witness.
-/

namespace KiwiLean.R411
open Central NearLarge Set
open Spline (sigma D)

variable {n k : ℕ} {L d τ : ℝ} {F : ℝ → ℝ}

theorem stationary_low (hn : 256 ≤ n) (hk : 3 ≤ k) (hu : k ≤ 37) (hL : 2 ≤ L)
    (hd : 0 < d) (hd' : d ≤ L/2) (hF : IntervalAdmissible n 0 L F)
    (hstat : iteratedDeriv (k+1) F d = 0) :
    |iteratedDeriv k F d| / D n k ≤ 3 / ((2*k+1:ℕ):ℝ) := by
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
    exact data.low (by omega)
  exact central_low hn hk hu grid hq hF hc hb' ⟨h,ht'⟩

theorem endpoint_low (hn : 256 ≤ n) (hk : 3 ≤ k) (hu : k ≤ 37) (hL : 2 ≤ L) :
    EndpointDominates n k L := by
  intro F hf
  obtain ⟨G,d,hg,hd,hp,hbound⟩ := left_peak (k := k) (by omega) (by linarith) hf
  rcases hd.1.eq_or_lt with h|h
  · exact ⟨G,hg,by rwa [←h] at hbound⟩
  have hz := peak_stationary (by omega) hg ⟨h,by linarith [hd.2]⟩ hp
  have low := stationary_low hn hk hu hL h hd.2 hg hz
  obtain ⟨f,hf',test⟩ := small_orders_coarse hn hk hu
  rw [Spline.Four.coarse,max_eq_left (small_near_le_central hn (by omega : k ≤ 49)),
    Spline.chebyshev_endpoint (by omega : 0 < n) (by omega : k ≤ n)] at test
  have hD : 0 < D n k := by unfold D; positivity
  have hh := (div_lt_div_iff_of_pos_right hD).mp (low.trans_lt test)
  exact ⟨f,hf'.restrict L,fun x hx => (hbound x hx).trans hh.le⟩

theorem karlin_low (hn : 256 ≤ n) (hk : 3 ≤ k) (hu : k ≤ 37) (hτ : sigma n ≤ τ) :
    Karlin n k τ := by
  obtain ⟨s,hs,he⟩ := stretch_exists (by omega) hτ
  exact karlin_of_dominates (by omega) hs he (endpoint_low hn hk hu (by linarith))

#print axioms stationary_low
#print axioms karlin_low
end KiwiLean.R411
