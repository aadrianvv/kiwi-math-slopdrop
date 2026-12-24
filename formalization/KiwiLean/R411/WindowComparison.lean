import KiwiLean.R411.WindowSound
import KiwiLean.R411.CapWitness
import KiwiLean.R411.SecondInterior

/-! # From verified stationary windows to endpoint comparison for all caps -/
namespace KiwiLean.R411.RationalJets
open Set Terminal Spline
variable {n k : ℕ} {τ L : ℝ} {J : ℚ} {t : List (ℕ × ℕ)}

theorem high (hk : k+1 < n) (hL : 2 ≤ L) (hp : 0 < J)
    (test : ∃ f : ℝ → ℝ, Admissible n f ∧ (J:ℝ) ≤ |iteratedDeriv k f 0|)
    (h : covers n k (min (d (n-1) k) J) J 0 t = true) : EndpointDominates n k L := by
  intro F hf
  obtain ⟨G,d',hg,hd,hm,hbound⟩ := left_peak (by omega : k < n) (by linarith) hf
  rcases hd.1.eq_or_lt with he|he
  · subst d'
    exact ⟨G,hg,hbound⟩
  have hz := peak_stationary hk hg ⟨he,by linarith [hd.2]⟩ hm
  obtain ⟨H,x,hH,hx,hz',he'⟩ := stationary_localize hk hL hg hd (by norm_num) hz
  rw [sub_zero] at hx
  have hs : 0 < sigma n := by unfold sigma; positivity
  have h1 := covers.sound h hk hs.le le_rfl hH hz' (C := J)
    (by exact_mod_cast hp) (by rw [Rat.cast_min]; exact min_le_right _ _)
    (mul_comm _ _).le (by simpa using hx.1) hx.2 (Or.inr rfl)
  obtain ⟨K,hK,hh⟩ := test
  exact ⟨K,hK.restrict L,fun a ha => (hbound a ha).trans (he'.le.trans (h1.trans hh))⟩

theorem low (hk : k+1 < n) (hl : 0 ≤ τ) (hu : τ ≤ sigma n)
    (hJ : (J:ℝ) ≤ D n k) (h : covers n k (min (d (n-1) k) J) J 0 t = true) :
    StationaryCap n k τ := by
  intro F d' hf hd hz
  obtain ⟨G,x,hg,hx,hz',he⟩ := stationary_localize hk (by norm_num) hf
    (a := 0) ⟨hd.1.le,by linarith [hd.2]⟩ (by norm_num) hz
  rw [sub_zero] at hx
  obtain ⟨H,hh,hH⟩ := cap_witness hk hl hu
  have hn : 0 < n := by omega
  have hn' : 0 < n-1 := by omega
  have hp : 0 < D n k := by unfold D; positivity
  have hs : 0 < sigma n := by unfold sigma; positivity
  obtain ⟨h1,h2⟩ := max_le_iff.mp hH
  have hv := (div_le_div_iff_of_pos_right hp).mp h1
  have h3 := (div_le_div_iff₀ hs hp).mp h2
  refine ⟨H,hh,he.le.trans (covers.sound h hk hl hu hg hz'
    ((by unfold D; positivity : 0 < D (n-1) k).trans_le hv) ?_ ?_ (by simpa using hx.1)
    hx.2 (Or.inr rfl))⟩
  · rw [Rat.cast_min,d_cast]
    exact (min_le_left _ _).trans hv
  linarith only [mul_le_mul_of_nonneg_right hJ hl,h3]

theorem karlin_of_windows (hk : k+1 < n) (hl : 0 ≤ τ) (hp : 0 < J)
    (test : ∃ f : ℝ → ℝ, Admissible n f ∧ (J:ℝ) ≤ |iteratedDeriv k f 0|)
    (h : covers n k (min (d (n-1) k) J) J 0 t = true) :
    Karlin n k τ := by
  rcases le_total (sigma n) τ with ht|ht
  · obtain ⟨s,hs,he⟩ := stretch_exists (by omega) ht
    exact karlin_of_dominates (by omega) hs he (high hk (by linarith) hp test h)
  obtain ⟨f,hf,hf'⟩ := test
  have hg := hf.restrict 2
  have hm (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 1) : 1+(-1)*x ∈ Icc (0:ℝ) 2 :=
    ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have ha : |(-1:ℝ)| = 1 := by norm_num
  have hg' : JetClass n (sigma n) 0 2 f := hg
  have he := cap_endpoint_bound (by omega : k < n) le_rfl (hg'.move (by omega) ha hm)
  rw [moved_abs hg' (by omega) ha,show (1:ℝ)+-1*1=0 by norm_num] at he
  exact karlin_of_cap hk hl ht (low hk hl ht (hf'.trans he) h)

#print axioms karlin_of_windows
end KiwiLean.R411.RationalJets
