import KiwiLean.R411.CapWitness
import KiwiLean.R411.NarrowSlope
import KiwiLean.R411.NarrowCentral
import KiwiLean.R411.KarlinQuarter

/-! # Karlin's endpoint identity for the first thirty derivative orders -/
namespace KiwiLean.R411
open Set Central NearLarge
open Spline (D sigma)
variable {n k : ℕ} {d L τ : ℝ} {F : ℝ → ℝ}

namespace Narrow
theorem edge_stationary (hn : 100 ≤ n) (hk : k = 1 ∨ k = 2 ∨ k = 3) (hL : 2 ≤ L)
    (hf : IntervalAdmissible n 0 L F) (hd : d ∈ Ioc 0 (L/2))
    (hz : iteratedDeriv (k+1) F d = 0) : |iteratedDeriv k F d| / D n k ≤ target k := by
  let c := max 0 (d-1)
  let x := 1+c-d
  have hc : 0 ≤ c := le_max_left _ _
  have hu : c+2 ≤ L := by
    unfold c
    rw [←le_sub_iff_add_le]
    exact max_le (by linarith) (by linarith [hd.2])
  have hx : x ∈ Icc (0:ℝ) 1 := by
    unfold x c
    rcases le_total 0 (d-1) with h|h
    · rw [max_eq_right h]; exact ⟨by linarith,by linarith⟩
    rw [max_eq_left h]; exact ⟨by linarith,by linarith [hd.1]⟩
  have he : c+1-x = d := by unfold x; ring
  have hg := hf.local hc hu
  rcases hk with rfl|hk
  · have hz' : iteratedDeriv 2 (localWindow F c) x = 0 := by
      rw [localWindow_deriv,he,hz,mul_zero]
    have h := first_stationary hn hg hx hz'
    rwa [localWindow_deriv,he,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul] at h
  have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 2) : c+1*t ∈ Icc (0:ℝ) L :=
    ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hG := JetClass.move (τ := sigma n) hf (by omega) abs_one hm
  have hm' : d-c ∈ Ioc (0:ℝ) 1 := by
    unfold c
    rcases le_total 0 (d-1) with h|h
    · rw [max_eq_right h]; exact ⟨by linarith,by linarith⟩
    rw [max_eq_left h]; exact ⟨by linarith [hd.1],by linarith⟩
  have hz' : iteratedDeriv (k+1) (rescale c 1 F) (d-c) = 0 := by
    rw [rescale_jet hf.1 (by omega),one_mul,add_sub_cancel, hz,mul_zero]
  have h := stationary hn hk hG hm' hz'
  rwa [rescale_jet hf.1 (by omega),one_mul,add_sub_cancel,one_pow,one_mul] at h

theorem edge_test (hn : 100 ≤ n) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ target k < |iteratedDeriv k f 0| / D n k := by
  obtain ⟨f,hf,he⟩ := second_test_theorem (n := n) (k := k) (z := 0.1)
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  rw [Spline.chebyshev_endpoint (by omega : 0 < n) (by omega : k ≤ n)] at he
  refine ⟨f,hf,lt_of_lt_of_le ?_ ((Quarter.small_fractional_bound hn (by omega) (by omega)).trans he)⟩
  have := Quarter.smallScale_pos k
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  rcases hk with rfl|rfl|rfl <;> norm_num [target,Quarter.smallScale,smallJet]

theorem endpoint_edges (hn : 100 ≤ n) (hk : k = 1 ∨ k = 2 ∨ k = 3) (hL : 2 ≤ L) :
    EndpointDominates n k L := by
  intro F hf
  obtain ⟨G,d,hg,hd,hp,hbound⟩ := left_peak (k := k) (by omega) (by linarith) hf
  rcases hd.1.eq_or_lt with h|h
  · exact ⟨G,hg,by rwa [←h] at hbound⟩
  have hz := peak_stationary (by omega) hg ⟨h,by linarith [hd.2]⟩ hp
  have hs := edge_stationary hn hk hL hg ⟨h,hd.2⟩ hz
  obtain ⟨f,hf',test⟩ := edge_test hn hk
  have hn' : 0 < n := by omega
  have hD : 0 < D n k := by unfold D; positivity
  have hh := (div_lt_div_iff_of_pos_right hD).mp (hs.trans_lt test)
  exact ⟨f,hf'.restrict L,fun x hx => (hbound x hx).trans hh.le⟩

theorem karlin_edges (hn : 100 ≤ n) (hk : k = 1 ∨ k = 2 ∨ k = 3) (hτ : 0 ≤ τ) : Karlin n k τ := by
  rcases le_total (sigma n) τ with h|h
  · obtain ⟨s,hs,he⟩ := stretch_exists (by omega) h
    exact karlin_of_dominates (by omega) hs he (endpoint_edges hn hk (by linarith))
  apply karlin_of_prev (by omega) hτ h
  intro F d hF hd hz
  have hs := edge_stationary hn hk (by norm_num : (2:ℝ) ≤ 2) (hF.mono h)
    ⟨hd.1,by linarith [hd.2]⟩ hz
  have hn' : 100 ≤ (n:ℝ) := by exact_mod_cast hn
  have hk' : (k:ℝ) ≤ 3 := by exact_mod_cast (show k ≤ 3 by omega)
  have hn0 : 0 < n := by omega
  have hD : 0 < D n k := by unfold D; positivity
  apply (div_le_div_iff_of_pos_right hD).mp
  refine hs.trans (le_trans ?_ (prev_floor (by omega) (by omega)))
  rw [Nat.cast_sub (by omega : k ≤ n),le_div_iff₀ (by positivity)]
  have he : target k ≤ 0.44 := by unfold target; split_ifs <;> norm_num
  linarith [mul_le_mul_of_nonneg_right he (show (0:ℝ) ≤ n by positivity)]

end Narrow

theorem karlin_first_thirty (hn : 100 ≤ n) (hl : 1 ≤ k) (hm : k ≤ 30)
    (hu : 4*k ≤ n) (hτ : 0 ≤ τ) :
    IsGreatest (pointSup n k τ '' Icc (-1:ℝ) 1) (pointSup n k τ 1) ∧
      pointSup n k τ 1 = pointSup n k τ (-1) := by
  by_cases hk : k ≤ 3
  · exact Narrow.karlin_edges hn (by omega) hτ
  exact karlin_quarter hn (by omega) hm hu hτ

#print axioms karlin_first_thirty
end KiwiLean.R411
