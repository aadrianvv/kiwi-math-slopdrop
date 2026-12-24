import KiwiLean.S0006.CrossoverSlices
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The limiting quartic distribution arises directly from physical horizontal
slices. An inverse radial moment removes two powers of the transverse radius
for each slope square, so the same kernel treats the normalization and the
second/fourth moments of the *sampled slope*, not just its latitude. -/
namespace KiwiLean.S0006.Quartic
open Filter MeasureTheory Real Set
open scoped Topology
noncomputable section

def scale (n : ℕ) : ℝ := sqrt (sqrt n)
def alphaN (n : ℕ) (k : ℝ) : ℝ := 1/2+k/sqrt n
def rad (n : ℕ) (k u : ℝ) : ℝ := crossRadiusSq (alphaN n k) (u/scale n)
def coeff (n : ℕ) (k u : ℝ) : ℝ :=
  4*(alphaN n k)^2/(1+sqrt (1+4*(alphaN n k)*(u/scale n)^2))^2
def qpow (n j : ℕ) : ℝ := ((n:ℝ)-1-2*j)/2
def kernel (n j : ℕ) (k u : ℝ) : ℝ :=
  if 0 < rad n k u then u^(2*j) * exp (qpow n j * log (rad n k u)) else 0
def limitKernel (j : ℕ) (k u : ℝ) : ℝ := u^(2*j)*exp (k*u^2-u^4/8)

lemma scale_sq (n : ℕ) : (scale n)^2 = sqrt n := sq_sqrt (sqrt_nonneg _)
lemma scale_four (n : ℕ) : (scale n)^4 = n := by
  calc _ = ((scale n)^2)^2 := by ring
       _ = _ := by rw [scale_sq,sq_sqrt (Nat.cast_nonneg _)]
lemma scale_tendsto : Tendsto scale atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

lemma rad_expand {n : ℕ} (hn : 0<n) (k u : ℝ) :
    (n:ℝ)*(rad n k u-1) = 2*k*u^2-coeff n k u*u^4 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : 0 < sqrt n := sqrt_pos.2 hn'
  have eq2 : (u/scale n)^2=u^2/sqrt n := by rw [div_pow,scale_sq]
  have eq4 : (u/scale n)^4=u^4/n := by rw [div_pow,scale_four]
  have hn2 := sq_sqrt hn'.le
  have hquad : (n:ℝ)*((2*alphaN n k-1)*(u/scale n)^2)=2*k*u^2 := by
    rw [eq2,alphaN,←hn2]
    rw [sqrt_sq hs.le]
    field_simp [hs.ne']
    ring
  let d := (1+sqrt (1+4*alphaN n k*(u/scale n)^2))^2
  have hd : 0 < d := by dsimp [d]; positivity
  have hquart : (n:ℝ)*(4*(alphaN n k)^2*(u/scale n)^4/d)=coeff n k u*u^4 := by
    rw [eq4]
    change (n:ℝ)*(4*(alphaN n k)^2*(u^4/n)/d)=4*(alphaN n k)^2/d*u^4
    field_simp [hn'.ne',hd.ne']
  change (n:ℝ)*(1+(2*alphaN n k-1)*(u/scale n)^2-4*(alphaN n k)^2*(u/scale n)^4/d-1)=_
  linarith

theorem pointwise {ks : ℕ → ℝ} {k : ℝ} (hks : Tendsto ks atTop (𝓝 k)) (j : ℕ) (u : ℝ) :
    Tendsto (fun n => kernel n j (ks n) u) atTop (𝓝 (limitKernel j k u)) := by
  have inv1 := tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have ha : Tendsto (fun n => alphaN n (ks n)) atTop (𝓝 (1/2:ℝ)) := by
    simpa [alphaN,div_eq_mul_inv] using (tendsto_const_nhds (x:=(1/2:ℝ))).add (hks.mul inv1)
  have hz : Tendsto (fun n => u/scale n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=u)).mul (tendsto_inv_atTop_zero.comp scale_tendsto)
  have hc : Tendsto (fun n => coeff n (ks n) u) atTop (𝓝 (1/4:ℝ)) := by
    unfold coeff
    convert (((tendsto_const_nhds (x:=(4:ℝ))).mul (ha.pow 2)).div
      (((tendsto_const_nhds (x:=(1:ℝ))).add
        (continuous_sqrt.continuousAt.tendsto.comp ((tendsto_const_nhds (x:=(1:ℝ))).add
          (((tendsto_const_nhds (x:=(4:ℝ))).mul ha).mul (hz.pow 2))))).pow 2) (by norm_num)) using 1
    · rfl
    · norm_num
  let L := 2*k*u^2-(1/4:ℝ)*u^4
  have hinc : Tendsto (fun n : ℕ => (n:ℝ)*(rad n (ks n) u-1)) atTop (𝓝 L) := by
    refine ((((tendsto_const_nhds (x:=(2:ℝ))).mul hks).mul_const (u^2)).sub
      (hc.mul_const (u^4))).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn using (rad_expand hn (ks n) u).symm
  have hnst : Tendsto (fun n : ℕ => ((n:ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun n => rad n (ks n) u-1) atTop (𝓝 0) := by
    have hh := hinc.mul hnst
    rw [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    field_simp [hn'.ne']
  have hrad : Tendsto (fun n => rad n (ks n) u) atTop (𝓝 1) := by
    simpa using hinv.add_const 1
  have hlog : Tendsto (fun n : ℕ => (n:ℝ)*log (rad n (ks n) u)) atTop (𝓝 L) := by
    simpa only [show ∀ x:ℝ,1+(x-1)=x by intro x; ring] using
      tendsto_nat_mul_log_one_add_of_tendsto hinc
  have hbare : Tendsto (fun n => log (rad n (ks n) u)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuousAt_log one_ne_zero).tendsto.comp hrad
  have hprod : Tendsto (fun n => qpow n j * log (rad n (ks n) u)) atTop (𝓝 (L/2)) := by
    have hcst : Tendsto (fun n : ℕ => (1+2*(j:ℝ))*log (rad n (ks n) u)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hbare.const_mul (1+2*(j:ℝ))
    have hh := (hlog.sub hcst).div_const 2
    rw [sub_zero] at hh
    refine hh.congr (fun n => ?_)
    dsimp [qpow]; ring
  have hh := (tendsto_const_nhds (x:=u^(2*j))).mul (continuous_exp.continuousAt.tendsto.comp hprod)
  change Tendsto _ _ (𝓝 (u^(2*j)*exp (k*u^2-u^4/8)))
  rw [show k*u^2-u^4/8 = L/2 by dsimp [L]; ring]
  refine hh.congr' ?_
  filter_upwards [hrad.eventually (eventually_gt_nhds (by norm_num : (0:ℝ)<1))] with n hn
  simp [kernel,hn]

end
end KiwiLean.S0006.Quartic
