import KiwiLean.R411.SecondInterior
import KiwiLean.R411.SecondWitness
import KiwiLean.R411.CapWitness

/-! # The second terminal derivative for every cap -/
namespace KiwiLean.R411
open Set Terminal
open Spline (D sigma)

variable {n k : ℕ} {τ L : ℝ}

theorem terminal_cap_witness (hn : 256 ≤ n) (hk : k+1 < n) (hl : 0 ≤ τ) (hu : τ ≤ sigma n)
    (hd : 0.15*sigma n ≤ D n k) :
    ∃ G : ℝ → ℝ, JetClass n τ (-1) 1 G ∧
      0.01*sigma n/n + 0.135*τ ≤ |iteratedDeriv k G 1| := by
  obtain ⟨G,hg,h⟩ := cap_witness hk hl hu
  refine ⟨G,hg,?_⟩
  have hn0 : 0 < n := by omega
  have hs : 0 < sigma n := by unfold sigma; positivity
  have hp : 0 < D n k := by linarith
  obtain ⟨h1,h2⟩ := max_le_iff.mp h
  have hf : 0.98/n ≤ D (n-1) k / D n k := by
    refine le_trans ?_ (prev_floor (by omega) (by omega))
    exact div_le_div_of_nonneg_right (by
      linarith [show (2:ℝ) ≤ ((n-k:ℕ):ℝ) by exact_mod_cast (show 2 ≤ n-k by omega)])
      (by positivity)
  have he : 0.98/n * (0.15*sigma n) ≤ |iteratedDeriv k G 1| :=
    (mul_le_mul_of_nonneg_left hd (by positivity : (0:ℝ) ≤ 0.98/n)).trans
      ((le_div_iff₀ hp).mp (hf.trans h1))
  have he' : τ/sigma n * (0.15*sigma n) ≤ |iteratedDeriv k G 1| :=
    (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ τ/sigma n)).trans
      ((le_div_iff₀ hp).mp h2)
  rw [show τ/sigma n * (0.15*sigma n) = 0.15*τ by field_simp] at he'
  rw [show 0.98/n * (0.15*sigma n) = 14.7*(0.01*sigma n/n) by ring] at he
  linarith only [he,he',show 0 ≤ 0.01*sigma n/n by positivity]

theorem second_high (hn : 256 ≤ n) (hL : 2 ≤ L) :
    EndpointDominates n (n-2) L := by
  intro F hf
  obtain ⟨G,d,hg,hd,hp,hbound⟩ := left_peak (by omega : n-2 < n) (by linarith) hf
  have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hp' : (0:ℝ) < (n:ℝ)-1 := by linarith
  have hs : 0 < sigma n := by unfold sigma; positivity
  rcases hd.1.eq_or_lt with h|h
  · subst d
    exact ⟨G,hg,hbound⟩
  have hz := peak_stationary (by omega) hg ⟨h,by linarith [hd.2]⟩ hp
  rcases le_total d (0.5-0.8/n) with h|h
  · rw [show n-2+1 = n-1 by omega] at hz
    obtain ⟨H,hh,hH⟩ := second_splice_endpoint hn hL hs.le le_rfl hg ⟨hd.1,h⟩ hz
    exact ⟨H,hh,fun x hx => (hbound x hx).trans hH⟩
  have h1 := second_far hn hs.le hL hg ⟨h,hd.2⟩ hz
  obtain ⟨H,hh,hH⟩ := second_witness hn
  have hc : sigma n/(4*n*((n:ℝ)-1)) + sigma n*(0.125+0.94/n) ≤ sigma n*(0.125+0.95/n) := by
    field_simp
    linarith
  exact ⟨H,hh.restrict L,fun x hx => (hbound x hx).trans (h1.trans (hc.trans hH))⟩

theorem second_low (hn : 256 ≤ n) (hl : 0 ≤ τ) (hu : τ ≤ sigma n) :
    StationaryCap n (n-2) τ := by
  intro F d hf hd hz
  have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < n := by omega
  have hp' : (0:ℝ) < (n:ℝ)-1 := by linarith
  have hs : 0 < sigma n := by unfold sigma; positivity
  rcases le_total d (0.5-0.8/n) with h|h
  · rw [show n-2+1 = n-1 by omega] at hz
    obtain ⟨H,hh,hH⟩ := second_splice_endpoint hn (by norm_num) hl hu hf ⟨hd.1.le,h⟩ hz
    have hm (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) : 1+(-1)*t ∈ Icc (0:ℝ) 2 :=
      ⟨by linarith [ht.2],by linarith [ht.1]⟩
    have ha : |(-1:ℝ)| = 1 := by norm_num
    refine ⟨_,hh.move hn0 ha hm,?_⟩
    rwa [moved_abs hh (by omega) ha,show (1:ℝ)+-1*1=0 by norm_num]
  have h1 := second_far hn hl (by norm_num) hf ⟨h,by linarith [hd.2]⟩ hz
  have hD : 0.15*sigma n ≤ D n (n-2) := by
    rw [second_D (by omega)]
    field_simp
    linarith
  obtain ⟨G,hg,hG⟩ := terminal_cap_witness hn (by omega) hl hu hD
  refine ⟨G,hg,h1.trans ((add_le_add ?_ ?_).trans hG)⟩
  · field_simp
    linarith
  rw [mul_comm τ]
  exact mul_le_mul_of_nonneg_right (by field_simp; linarith) hl

theorem karlin_second_last (hn : 256 ≤ n) (hτ : 0 ≤ τ) :
    IsGreatest (pointSup n (n-2) τ '' Icc (-1:ℝ) 1) (pointSup n (n-2) τ 1) ∧
      pointSup n (n-2) τ 1 = pointSup n (n-2) τ (-1) := by
  rcases le_total (sigma n) τ with h|h
  · obtain ⟨s,hs,he⟩ := stretch_exists (by omega) h
    exact karlin_of_dominates (by omega) hs he (second_high hn (by linarith))
  exact karlin_of_cap (by omega) hτ h (second_low hn hτ h)

#print axioms karlin_second_last
end KiwiLean.R411
