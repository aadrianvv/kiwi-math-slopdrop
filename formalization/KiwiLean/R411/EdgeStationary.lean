import KiwiLean.R411.EdgeCentral
import KiwiLean.R411.ShiftedSlope
import KiwiLean.R411.CapInterpolation

/-! # A common stationary bound and endpoint test for orders one and two -/

namespace KiwiLean.R411
open Central NearLarge Set Real
open Spline (D D_eval chebyshev_endpoint sigma)

variable {n k : ℕ} {d L : ℝ} {F : ℝ → ℝ}

theorem first_stationary (hn : 256 ≤ n) (hf : IntervalAdmissible n (-1) 1 F)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hz : iteratedDeriv 2 F x = 0) :
    |iteratedDeriv 1 F x| / D n 1 ≤ 0.47 := by
  have hn' : 0 < n := by omega
  have hD : D n 1 = (n:ℝ)^2 := by
    rw [←D_eval hn' (by omega : 1 ≤ n),Function.iterate_one,Polynomial.Chebyshev.derivative_T_eval_one]
    norm_num
  rw [hD,div_le_iff₀ (by positivity)]
  rcases le_total x 0.5 with h|h
  · exact central_slope hn hf ⟨hx.1,h⟩
  exact Alternation.near_slope hn hf ⟨h,hx.2⟩ hz

theorem second_stationary (hn : 256 ≤ n) (hf : IntervalAdmissible n 0 2 F)
    (hd : d ∈ Ioc (0:ℝ) 1) (hz : iteratedDeriv 3 F d = 0) :
    |iteratedDeriv 2 F d| / D n 2 ≤ 0.47 := by
  have hn' : 0 < n := by omega
  have hb := scale_pos (show 2 < n by omega)
  let t := scale n 2*d
  have ht := mul_pos hb hd.1
  have ht' : t ≤ scale n 2 := mul_le_of_le_one_right hb.le hd.2
  have he : 0+t/scale n 2 = d := by unfold t; rw [zero_add,mul_div_cancel_left₀ _ hb.ne']
  have hk : 2+1 < n := by omega
  obtain ⟨u,i,grid,inc,hq⟩ := chebyshev_nodes hk
  rcases lt_or_ge t (u i) with h|h
  · have hs := sectionJet_stationary hk hf.1 he hz
    have q := near_cap hk (by omega) (by norm_num : (0:ℝ) < 1) grid inc hq
      (by rw [one_mul] : sigma n ≤ 1*sigma n) le_rfl hf ht h hs
    have hD : 0 < D n 2 := by unfold D; positivity
    rw [sectionJet,he,abs_div,abs_of_pos hD] at q
    refine q.trans ?_
    have hβ : 0.5 ≤ beta n 2 := by
      rw [beta,le_div_iff₀ hb,scale,scale]
      norm_num
      nlinarith [show 256 ≤ (n:ℝ) by exact_mod_cast hn]
    have hr : 200 ≤ ((n-2:ℕ):ℝ) := by exact_mod_cast (show 200 ≤ n-2 by omega)
    have hh : 100 ≤ ((n-2:ℕ):ℝ)*beta n 2 := by nlinarith
    have hv := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 1 by norm_num) (by norm_num) hh
    push_cast
    linarith
  have q := central_curvature hn grid hq (hf.local (c := 0) le_rfl (by norm_num)) ⟨h,ht'⟩
  rwa [localWindow_deriv,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    show 0+1-coord (scale n 2) t = d by rw [coord]; linarith] at q

theorem edge_stationary (hn : 256 ≤ n) (hk : k = 1 ∨ k = 2) (hL : 2 ≤ L)
    (hf : IntervalAdmissible n 0 L F) (hd : d ∈ Ioc 0 (L/2))
    (hz : iteratedDeriv (k+1) F d = 0) : |iteratedDeriv k F d| / D n k ≤ 0.47 := by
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
  rcases hk with rfl|rfl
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
  have hz' : iteratedDeriv 3 (rescale c 1 F) (d-c) = 0 := by
    rw [rescale_jet hf.1 (by omega),one_mul,add_sub_cancel, hz,mul_zero]
  have h := second_stationary hn hG hm' hz'
  rwa [rescale_jet hf.1 (by omega),one_mul,add_sub_cancel,one_pow,one_mul] at h

theorem edge_test (hn : 256 ≤ n) (hk : k = 1 ∨ k = 2) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ 0.47 < |iteratedDeriv k f 0| / D n k := by
  obtain ⟨f,hf,he⟩ := second_test_theorem (n := n) (k := k) (z := 0.1)
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  rw [chebyshev_endpoint (by omega : 0 < n) (by omega : k ≤ n)] at he
  refine ⟨f,hf,lt_of_lt_of_le ?_ ((small_fractional_bound hn (by omega) (by omega)).trans he)⟩
  have := smallScale_pos k
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  rcases hk with rfl|rfl <;> norm_num [smallScale,smallJet]

#print axioms edge_stationary
#print axioms edge_test
end KiwiLean.R411
