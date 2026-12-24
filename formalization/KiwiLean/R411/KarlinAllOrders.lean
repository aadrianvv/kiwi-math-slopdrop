import KiwiLean.R411.ThirdBarrier
import KiwiLean.R411.ThirdWitness
import KiwiLean.R411.KarlinEdges
import KiwiLean.R411.KarlinPenultimate
import KiwiLean.R411.KarlinHigh

/-! # Karlin's endpoint conjecture in the terminal orders

At order n−3 the initial comparison runs through distance 0.44.
Beyond it the trapezoid estimate is beaten by a single-knot test.
The polynomial witnesses cover every cap below the Chebyshev value.
-/
namespace KiwiLean.R411
open Set Terminal Collar
open Spline (sigma)

variable {n k : ℕ} {τ L : ℝ}

theorem third_high_of_hundred (hn : 100 ≤ n) (hL : 2 ≤ L) :
    EndpointDominates n (n-3) L := by
  intro F hf
  obtain ⟨G,d,hg,hd,hp,hbound⟩ := left_peak (by omega : n-3 < n) (by linarith) hf
  rcases hd.1.eq_or_lt with h|h
  · subst d
    exact ⟨G,hg,hbound⟩
  rcases le_total d 0.44 with h'|h'
  · have hd' : d ∈ Ioc (0:ℝ) 0.44 := ⟨h,h'⟩
    obtain ⟨hl,hu⟩ := third_bounds hd'
    have hb : thirdWidth d ∈ Ioc (0:ℝ) (7/15) := ⟨h.trans hl,by linarith⟩
    have hh := (alternant_exists (by omega : 100 ≤ n) hL hb).pairs (by omega) hL hb
    have ht : ControlsTerms n (n-3) (thirdWidth d) d := fun hc => third_term_of_hundred hn (by omega) hd' hc
    have he := hh.dominance_of_terms (by omega) ⟨h,hl.le⟩ ht
    obtain ⟨H,hH,hm⟩ := Collar.compare (by omega) hL ⟨hb.1,by linarith⟩ ⟨h.le,hl.le⟩
      (third_gain_of_hundred hn (by omega) hd') he hg
    exact ⟨H,hH,fun x hx => (hbound x hx).trans hm.le⟩
  have hz := peak_stationary (by omega) hg ⟨h,by linarith [hd.2]⟩ hp
  have h1 := third_far_of_hundred hn hL hg ⟨h',hd.2⟩ hz
  obtain ⟨H,hh,hH⟩ := third_witness (by omega : 4 ≤ n)
  exact ⟨H,hh.restrict L,fun x hx => (hbound x hx).trans (h1.trans hH)⟩

theorem karlin_third_last_of_hundred (hn : 100 ≤ n) (hτ : 0 ≤ τ) : Karlin n (n-3) τ := by
  rcases le_total (sigma n) τ with h|h
  · obtain ⟨s,hs,he⟩ := stretch_exists (by omega) h
    exact karlin_of_dominates (by omega) hs he (third_high_of_hundred hn (by linarith))
  exact karlin_of_cap (by omega) hτ h (third_low_of_hundred hn hτ h)

theorem third_high (hn : 256 ≤ n) (hL : 2 ≤ L) :
    EndpointDominates n (n-3) L :=
  third_high_of_hundred (by omega) hL

theorem karlin_third_last (hn : 256 ≤ n) (hτ : 0 ≤ τ) : Karlin n (n-3) τ :=
  karlin_third_last_of_hundred (by omega) hτ

theorem karlin_all_orders (hk : 1 ≤ k) (hr : k < n)
    (range : 256 ≤ n ∨ (50 ≤ k ∧ 50 ≤ n-k)) (hτ : 0 ≤ τ) :
    IsGreatest (pointSup n k τ '' Icc (-1:ℝ) 1) (pointSup n k τ 1) ∧
      pointSup n k τ 1 = pointSup n k τ (-1) := by
  by_cases hs : k+4 ≤ n
  · exact karlin_through_n_minus_four hk hs range hτ
  have hn : 256 ≤ n := by omega
  rcases (show k = n-1 ∨ k = n-2 ∨ k = n-3 by omega) with rfl|rfl|rfl
  · exact karlin_penultimate hn hτ
  · exact karlin_second_last hn hτ
  exact karlin_third_last hn hτ

#print axioms karlin_third_last_of_hundred
#print axioms karlin_all_orders
end KiwiLean.R411
