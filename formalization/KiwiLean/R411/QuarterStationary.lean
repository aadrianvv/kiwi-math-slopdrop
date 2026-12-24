import KiwiLean.R411.QuarterAmplitude
import KiwiLean.R411.NearLow
import KiwiLean.R411.PolynomialCap

/-! # The polynomial-cap comparison in the first quarter of the orders -/
namespace KiwiLean.R411.Quarter
open Central NearLarge Set
open Spline (sigma D)

variable {n k : ℕ} {L d τ : ℝ} {F : ℝ → ℝ}

theorem stationary_low (hn : 100 ≤ n) (hk : 3 ≤ k) (hu : 4*k ≤ n) (hL : 2 ≤ L)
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

theorem below_cap (hn : 100 ≤ n) (hk : 3 ≤ k) (hu : 4*k ≤ n)
    (hτ : 0 ≤ τ) (h : τ ≤ sigma n) : Karlin n k τ := by
  apply karlin_of_prev (by omega) hτ h
  intro F d hF hd hz
  have hs := stationary_low hn hk hu (by norm_num : (2:ℝ) ≤ 2) hd.1
    (by linarith [hd.2]) (hF.mono h) hz
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  have hu' : 4*(k:ℝ) ≤ n := by exact_mod_cast hu
  have hD : 0 < D n k := by unfold D; positivity
  apply (div_le_div_iff_of_pos_right hD).mp
  rw [prev_ratio (by omega) (by omega)]
  refine hs.trans (le_trans (b := 1/2) ?_ ?_)
  · push_cast
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [div_le_div_iff₀ (by norm_num) (by have : 0 < (n:ℝ)-1 := (by linarith); positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hu' (show (0:ℝ) ≤ n by positivity)]

#print axioms below_cap
end KiwiLean.R411.Quarter
