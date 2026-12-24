import KiwiLean.R411.TerminalLow
import KiwiLean.R411.TerminalSpline

/-! # The penultimate derivative, for every cap and all n ≥ 100 -/
namespace KiwiLean.R411
open Set Terminal
open Spline (D sigma)

variable {n : ℕ} {τ L : ℝ}

theorem penultimate_high_of_hundred (hn : 100 ≤ n) (hL : 2 ≤ L) :
    EndpointDominates n (n-1) L := by
  intro F hf
  obtain ⟨G,d,hg,hd,_,hbound⟩ := left_peak (by omega : n-1 < n) (by linarith) hf
  have hs : 0 < sigma n := by unfold sigma; positivity
  rcases le_total d (0.5-0.4/n) with h|h
  · obtain ⟨H,hh,hH⟩ := splice_endpoint_of_hundred hn hL hs.le le_rfl hg ⟨hd.1,h⟩
    exact ⟨H,hh,fun x hx => (hbound x hx).trans hH⟩
  have h1 := far_bound_of_hundred hn hs.le hL hg ⟨h,hd.2⟩
  obtain ⟨H,hh,hH⟩ := two_knot_of_hundred hn
  have hn0 : 0 < n := by omega
  have hc : sigma n/(2*n) + sigma n*(0.5+1.47/n) ≤ sigma n*(0.5+1.98/n) := by
    field_simp
    linarith
  exact ⟨H,hh.restrict L,fun x hx => (hbound x hx).trans (h1.trans (hc.trans hH))⟩

theorem karlin_penultimate_of_hundred (hn : 100 ≤ n) (hτ : 0 ≤ τ) :
    IsGreatest (pointSup n (n-1) τ '' Icc (-1:ℝ) 1) (pointSup n (n-1) τ 1) ∧
      pointSup n (n-1) τ 1 = pointSup n (n-1) τ (-1) := by
  have hk : n-1 < n := by omega
  rcases le_total (sigma n) τ with h|h
  · obtain ⟨s,hs,he⟩ := stretch_exists (by omega) h
    exact karlin_of_dominates hk hs he (penultimate_high_of_hundred hn (by linarith))
  have bounded (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : BddAbove (jetValues n (n-1) τ t) := by
    refine ⟨D n (n-1),?_⟩
    rintro _ ⟨F,hF,rfl⟩
    obtain ⟨G,hG,h'⟩ := low_transfer_of_hundred hn hτ h hF abs_one
    exact (h' t ht).trans (cap_endpoint_bound hk h hG)
  have sup_le (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) (e : ℝ) (he : |e| = 1) :
      pointSup n (n-1) τ x ≤ pointSup n (n-1) τ e := by
    apply csSup_le (jetValues_nonempty hτ _ _ _)
    rintro _ ⟨F,hF,rfl⟩
    obtain ⟨G,hG,h'⟩ := low_transfer_of_hundred hn hτ h hF he
    exact (h' x hx).trans (le_csSup (bounded e (abs_le.mp he.le)) ⟨G,hG,rfl⟩)
  have hp : (1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨by norm_num,le_rfl⟩
  have hm : (-1:ℝ) ∈ Icc (-1:ℝ) 1 := ⟨le_rfl,by norm_num⟩
  refine ⟨⟨⟨1,hp,rfl⟩,?_⟩,le_antisymm (sup_le _ hp _ (by norm_num)) (sup_le _ hm _ abs_one)⟩
  rintro _ ⟨t,ht,rfl⟩
  exact sup_le t ht _ abs_one

theorem penultimate_high (hn : 256 ≤ n) (hL : 2 ≤ L) :
    EndpointDominates n (n-1) L :=
  penultimate_high_of_hundred (by omega) hL

theorem karlin_penultimate (hn : 256 ≤ n) (hτ : 0 ≤ τ) :
    IsGreatest (pointSup n (n-1) τ '' Icc (-1:ℝ) 1) (pointSup n (n-1) τ 1) ∧
      pointSup n (n-1) τ 1 = pointSup n (n-1) τ (-1) :=
  karlin_penultimate_of_hundred (by omega) hτ

#print axioms karlin_penultimate_of_hundred
end KiwiLean.R411
