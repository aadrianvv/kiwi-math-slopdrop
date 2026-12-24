import KiwiLean.R411.NodalExtrema

/-! # Comparison at the endpoint and the Chebyshev stationary points

The strict contraction argument gives the nodal bounds for a Lipschitz
top jet, with no hypothesis of an everywhere defined nth derivative.
-/
noncomputable section
namespace KiwiLean.R411.Alternation
open Set Polynomial Polynomial.Chebyshev

variable {f g : ℝ → ℝ} {n k : ℕ} {x : ℝ}

theorem Samples.not_nonpos (h : Samples f 2) (hf : ∀ t ∈ Icc (-1:ℝ) 1, f t ≤ 0) : False := by
  obtain ⟨s,u,hx,_,hs⟩ := h
  have h0 := hs 0 (by decide)
  have h1 := hs 1 (by decide)
  norm_num at h0 h1
  rcases le_total 0 s with hp|hp
  · linarith [mul_nonpos_of_nonneg_of_nonpos hp (hf _ (hx 0 (by decide)))]
  · linarith [mul_nonneg_of_nonpos_of_nonpos hp (hf _ (hx 1 (by decide)))]

theorem Samples.not_nonneg (h : Samples f 2) (hf : ∀ t ∈ Icc (-1:ℝ) 1, 0 ≤ f t) : False := by
  obtain ⟨s,u,hx,_,hs⟩ := h
  have h0 := hs 0 (by decide)
  have h1 := hs 1 (by decide)
  norm_num at h0 h1
  rcases le_total 0 s with hp|hp
  · linarith [mul_nonneg hp (hf _ (hx 1 (by decide)))]
  · linarith [mul_nonpos_of_nonpos_of_nonneg hp (hf _ (hx 0 (by decide)))]

theorem Samples.not_min (h : Samples f 2) (hd : Differentiable ℝ f)
    (hm : MonotoneOn (deriv f) (Icc (-1) 1)) (hx : x ∈ Icc (-1:ℝ) 1)
    (hz : f x = 0) (hz' : deriv f x = 0) : False := by
  apply h.not_nonneg
  intro t ht
  rcases lt_trichotomy t x with h|h|h
  · obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope f h hd.continuous.continuousOn hd.differentiableOn
    have hh := hm ⟨ht.1.trans hu.1.le,hu.2.le.trans hx.2⟩ hx hu.2.le
    rw [hz',he,hz,div_nonpos_iff] at hh
    rcases hh with hh|hh <;> linarith
  · exact h ▸ hz.ge
  · obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope f h hd.continuous.continuousOn hd.differentiableOn
    have hh := hm hx ⟨hx.1.trans hu.1.le,hu.2.le.trans ht.2⟩ hu.1.le
    rw [hz',he,hz,div_nonneg_iff] at hh
    rcases hh with hh|hh <;> linarith

theorem Samples.clash (h : Samples (iteratedDeriv k f) (n-k+2))
    (hf : ContDiff ℝ (n-1:ℕ) f) (hk : k < n)
    (hm : MonotoneOn (iteratedDeriv (n-1) f) (Icc (-1) 1)) : False := by
  have hs := iterated_smooth hk hf
  have h' := (h.shorten (show 3+(n-k-1) ≤ n-k+2 by omega)).iterate hs le_rfl
  rw [iterated_compose,show n-k-1+k = n-1 by omega] at h'
  exact h'.not_monotone hm

theorem endpoint_nonzero (h : Samples f (n+1)) (hf : ContDiff ℝ (n-1:ℕ) f)
    (hk : k < n) (hm : MonotoneOn (iteratedDeriv (n-1) f) (Icc (-1) 1)) :
    iteratedDeriv k f 1 ≠ 0 := by
  intro hz
  have hs := (h.shorten (show n-k+1+k ≤ n+1 by omega)).iterate hf (by omega)
  by_cases hk' : k+1 < n
  · have hh := hs.endpoint ((contDiff_nat_iff_iteratedDeriv.mp hf).2 _ (by omega)) hz
    rw [←iteratedDeriv_succ,show n-k+1 = n-(k+1)+2 by omega] at hh
    exact hh.clash hf hk' hm
  rw [show n-1 = k by omega] at hm
  apply (hs.shorten (show 2 ≤ n-k+1 by omega)).not_nonpos
  intro t ht
  exact (hm ht ⟨by norm_num,le_rfl⟩ ht.2).trans_eq hz

theorem excludes_double (h : Samples f n) (hf : ContDiff ℝ (n-1:ℕ) f)
    (hk : k+1 < n) (hm : MonotoneOn (iteratedDeriv (n-1) f) (Icc (-1) 1))
    (hx : x ∈ Icc (-1:ℝ) 1) (hz : iteratedDeriv k f x = 0)
    (hz' : iteratedDeriv (k+1) f x = 0) : False := by
  have hs := (h.shorten (show n-k+k ≤ n by omega)).iterate hf (by omega)
  have hd := (contDiff_nat_iff_iteratedDeriv.mp hf).2 k (by omega)
  rw [iteratedDeriv_succ] at hz'
  by_cases hk' : k+2 < n
  · have hd' := (contDiff_nat_iff_iteratedDeriv.mp hf).2 (k+1) (by omega)
    rw [iteratedDeriv_succ] at hd'
    have hh := hs.double hd hd' hx hz hz'
    rw [←iteratedDeriv_succ,←iteratedDeriv_succ,show n-k = n-(k+2)+2 by omega] at hh
    exact hh.clash hf hk' hm
  rw [show n-1 = k+1 by omega,iteratedDeriv_succ] at hm
  exact (hs.shorten (by omega : 2 ≤ n-k)).not_min hd hm hx hz hz'

end KiwiLean.R411.Alternation

namespace KiwiLean.R411
open Alternation Set Polynomial Polynomial.Chebyshev

theorem nodal_comparison {n k : ℕ} (hk : k < n) : NodalComparison n k := by
  intro g hg x hx hnode
  have hn : 0 < n := by omega
  by_contra! h
  have hgx : 0 < |iteratedDeriv k g x| := (abs_nonneg _).trans_lt h
  let r := (derivative^[k] (T ℝ n)).eval x / iteratedDeriv k g x
  have hr : |r| < 1 := by unfold r; rw [abs_div]; exact (div_lt_one hgx).mpr h
  have he : r * iteratedDeriv k g x = (derivative^[k] (T ℝ n)).eval x :=
    div_mul_cancel₀ _ (abs_pos.mp hgx)
  rcases hnode with hnode|hnode
  · subst x
    apply endpoint_nonzero (alternating_zero hn hg hr) (smooth_perturb hg r 0) hk
      (monotone_top hn hg hr 0)
    rw [jet hg hk,he,zero_mul,add_zero,sub_self]
  have hk' : k+1 < n := by
    by_contra! h'
    rw [show k+1 = n by omega,top hn] at hnode
    exact (by unfold Spline.sigma; positivity : 0 < Spline.sigma n).ne' hnode
  let c := r * iteratedDeriv (k+1) g x / (derivative^[k+2] (T ℝ n)).eval x
  apply excludes_double (k := k) (alternating hn hg hr c) (smooth_perturb hg r c)
    hk' (monotone_top hn hg hr c) hx
  · rw [jet hg hk,hnode,mul_zero,add_zero,he,sub_self]
  · have hc : c * (derivative^[k+2] (T ℝ n)).eval x = r * iteratedDeriv (k+1) g x :=
      div_mul_cancel₀ _ (simple hk' hx hnode)
    rw [jet hg hk',hnode,zero_add,hc,sub_self]

#print axioms nodal_comparison
end KiwiLean.R411
