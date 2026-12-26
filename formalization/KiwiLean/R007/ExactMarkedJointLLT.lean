import Mathlib.Analysis.Real.Pi.Bounds
import KiwiLean.R007.ExactMarkedArcTransfer
import KiwiLean.R007.ExactMarkedChargeLink
import KiwiLean.R007.ExactMarkedGaussianSlice
/-! Genuine marked point-mass convergence at an integer target, from
the damped physical characteristic and a joint CLT for the integer
charge and all chosen observables; the mark is never conditioned
independently of that charge. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.MacroBridge
open MeasureTheory ProbabilityTheory Filter Real Finset Set
open scoped ENNReal Topology

theorem mark_main_arc (N:ℕ){s aρ A:ℝ}(sp:0<s)(rp:0<aρ)(ap:0<A)(cap:s^2≤A*(N:ℝ)^3)
    {z:ℝ}(lo:(N:ℝ)*|z|≤2*s):
    -aρ*(N:ℝ)*min 1 (((N:ℝ)*|z|/(2*s))^2)≤-(aρ/(4*A))*z^2:=by
  have x0:0≤(N:ℝ)*|z|/(2*s):=by positivity
  have x1:(N:ℝ)*|z|/(2*s)≤1:=(div_le_one (by positivity)).mpr lo
  rw [min_eq_right (pow_le_one₀ x0 x1)]
  have C:aρ/(4*A)≤aρ*(N:ℝ)^3/(4*s^2):=by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith only[mul_le_mul_of_nonneg_left cap rp.le]
  have E:-aρ*(N:ℝ)*(((N:ℝ)*|z|/(2*s))^2)=-(aρ*(N:ℝ)^3/(4*s^2))*z^2:=by
    rw [div_pow,mul_pow,sq_abs];ring
  rw [E];exact mul_le_mul_of_nonneg_right (neg_le_neg C) (sq_nonneg _)

theorem priced_marked_lattice {Ω:ℕ→Type*}[∀j,MeasurableSpace (Ω j)]
    (μ:∀j,Measure (Ω j))[∀j,IsProbabilityMeasure (μ j)](Q:∀j,Ω j→ℕ)(G:∀j,Ω j→ℂ)
    (qm:∀j,Measurable (Q j))(gm:∀j,Measurable (G j))(gb:∀j z,‖G j z‖≤1)(n N:ℕ→ℕ)(s:ℕ→ℝ)
    (nn:∀j,1≤N j)(sp:∀j,0<s j){A c K varA cov varG ξ:ℝ}(ap:0<A)(cp:0<c)(kp:0≤K)(vp:0<varA)
    (scale:∀j,(s j)^2≤A*(N j:ℝ)^3)(large:Tendsto (fun j=>2*s j/(N j:ℝ)) atTop atTop)
    (tail:Tendsto (fun j=>s j*exp (-c*(N j:ℝ))) atTop (𝓝 0))
    (arc:∀j θ,|θ|≤Real.pi→‖mixedIntegrand (μ j) (Q j) (G j) (n j) θ‖≤K*exp (-c*(N j:ℝ)*min 1 (((N j:ℝ)*|θ|/2)^2)))
    (point:∀z,Tendsto (fun j=>mixedIntegrand (μ j) (Q j) (G j) (n j) (z/s j)) atTop (𝓝 (markedProfile varA cov varG ξ z))):
    Tendsto (fun j=>(s j:ℂ)*(∫x in {w|Q j w=n j},G j x ∂μ j)) atTop
      (𝓝 (markedSlice varA cov varG ξ/((2*Real.pi:ℝ):ℂ))):=by
  let F:=fun j z=>mixedIntegrand (μ j) (Q j) (G j) (n j) (z/s j)
  let R:=fun j=>2*s j/(N j:ℝ)
  let q:=fun j=>K*exp (-c*(N j:ℝ))
  have N1(j):1≤(N j:ℝ):=by exact_mod_cast nn j
  have Np(j):0<(N j:ℝ):=zero_lt_one.trans_le (N1 j)
  have cut(j):R j≤Real.pi*s j:=(div_le_self (by positivity [sp j]) (N1 j)).trans
    (mul_le_mul_of_nonneg_right (by linarith only[Real.pi_gt_three]:2≤Real.pi) (sp j).le)
  have envelope(j)(z:ℝ)(h:|z|≤Real.pi*s j):
      ‖F j z‖≤K*exp (-c*(N j:ℝ)*min 1 (((N j:ℝ)*|z|/(2*s j))^2)):=by
    have H:|z/s j|≤Real.pi:=by rw[abs_div,abs_of_pos (sp j)];exact (div_le_iff₀ (sp j)).mpr h
    have E:=arc j _ H;rw [abs_div,abs_of_pos (sp j)] at E
    have eq : (N j:ℝ) * (|z| / s j) / 2 = (N j:ℝ) * |z| / (2*s j) := by ring
    rw [eq] at E
    exact E
  have QL:Tendsto (fun j=>2*Real.pi*s j*q j) atTop (𝓝 0):=by
    convert tail.const_mul (2*Real.pi*K) using 1
    · funext j;dsimp[q];ring
    · ring
  have H:=moving_complex_arc_limit F (markedProfile varA cov varG ξ) s R q
      (fun j z=>mix_mark_bound (μ j) (Q j) (G j) (n j) 1 (gb j) (z/s j))
      (fun j=>(mix_measurable (μ j) (Q j) (G j) (n j) (qm j) (gm j)).comp (measurable_id.div_const _))
      (a:=c/(4*A)) (by positivity) kp sp cut large (fun j=>by dsimp[q];positivity) QL
      (fun j z hz=>(envelope j z (hz.trans (cut j))).trans (mul_le_mul_of_nonneg_left
          (exp_le_exp.mpr (mark_main_arc _ (sp j) cp ap (scale j) (by have g:|z| *(N j:ℝ)≤2*s j:=(le_div_iff₀ (Np j)).mp hz;linarith))) kp))
      (fun j z hz hy=>by
        have v:1≤(N j:ℝ)*|z|/(2*s j):=by
          apply (one_le_div (by positivity [sp j])).mpr
          have g:2*s j≤|z| *(N j:ℝ):=(div_le_iff₀ (Np j)).mp hz
          linarith only[g]
        simpa [q,min_eq_left (one_le_pow₀ v)] using envelope j z hy) point
  rw [integrated_marked_profile vp] at H
  apply (H.div_const ((2*Real.pi:ℝ):ℂ)).congr;intro j
  rw [show (∫z in Ioc (-Real.pi*s j) (Real.pi*s j), F j z)=_ from
    scaled_marked_inversion (μ j) (Q j) (G j) (n j) (qm j) (gm j) 1 (gb j) (sp j)]
  have nz:((2*Real.pi:ℝ):ℂ)≠0:=by exact_mod_cast (show 2*Real.pi≠0 by positivity)
  push_cast at nz ⊢
  field_simp

#print axioms priced_marked_lattice
end KiwiLean.R007.BlockFourier.MacroBridge
