import KiwiLean.R411.HighTable
import KiwiLean.R411.HighGridSound
import KiwiLean.R411.SecondInterior

/-! # The finite high-cap endpoint comparison

For k ≥ 0.7 n the collar supplies the first 0.18 units of the interval.
In all other cases the stationary windows reach the endpoint itself.
-/
namespace KiwiLean.R411.HighTable
open Set Terminal RationalJets
open Spline (sigma D)
variable {n k : ℕ} {L : ℝ}

theorem endpoint (hn : 17 ≤ n) (hu : n < 100) (hk : 1 ≤ k) (hr : k+4 ≤ n) (hL : 2 ≤ L)
    (hv : Verified n)
    (test : ∃ f : ℝ → ℝ, Admissible n f ∧ (score n k:ℝ)/10^9 * D n k ≤ |iteratedDeriv k f 0|) :
    EndpointDominates n k L := by
  intro F hf
  obtain ⟨G,d',hg,hd,hm,hbound⟩ := left_peak (by omega : k < n) (by linarith) hf
  rcases hd.1.eq_or_lt with he|he
  · subst d'
    exact ⟨G,hg,hbound⟩
  let a : ℝ := if 7*n ≤ 10*k then 0.18 else 0
  by_cases ha : d' < a
  · unfold a at ha
    split_ifs at ha with hc
    · obtain ⟨H,hH,hh⟩ := near hn hu hc hr ⟨he,ha.le⟩ hL hg
      exact ⟨H,hH,fun x hx => (hbound x hx).trans hh.le⟩
    exact (he.not_ge ha.le).elim
  have hkn : k+1 < n := by omega
  have hz := peak_stationary hkn hg ⟨he,by linarith [hd.2]⟩ hm
  obtain ⟨H,x,hH,hx,hz',he'⟩ := stationary_localize hkn hL hg
    ⟨le_of_not_gt ha,hd.2⟩ (by unfold a; split_ifs <;> norm_num) hz
  have hxx : x ∈ Icc (0:ℝ) 1 := by
    refine ⟨hx.1,hx.2.trans ?_⟩
    unfold a
    split_ifs <;> norm_num
  have hc : 7*n ≤ 10*k → x ≤ 0.82 := by
    intro ht
    have hh := hx.2
    rw [show a = 0.18 by exact ite_eq_left ht] at hh
    linarith
  obtain ⟨hp,t,ht⟩ := hv k hk hr
  have heq : (jetTarget n k : ℝ) = (score n k:ℝ)/10^9 * D n k := by
    rw [jetTarget,Rat.cast_mul,d_cast,ratio]
    push_cast
    rfl
  have hn0 : 0 < n := by omega
  have hpos : 0 < (jetTarget n k : ℝ) := by rw [heq]; unfold D; positivity
  have h1 := grid_bound hn hkn (by omega) ht hpos hH hz' hxx hc (by simpa using hx.1) (Or.inr rfl)
  obtain ⟨K,hK,hh⟩ := test
  rw [heq] at h1
  exact ⟨K,hK.restrict L,fun z hz => (hbound z hz).trans (he'.le.trans (h1.trans hh))⟩

#print axioms endpoint
end KiwiLean.R411.HighTable
