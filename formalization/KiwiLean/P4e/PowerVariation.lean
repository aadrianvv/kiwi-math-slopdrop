import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith

/-! A two-sided quantitative difference-quotient estimate for power laws
with relative power-saving errors. The scale x^(1+δ/2) balances the two
error terms. Bernoulli's inequalities for p and 1-p give the required
second-order control uniformly in the exponent. -/
namespace KiwiLean.P4e
open Filter Real
open scoped Topology
noncomputable section

def PowerApprox (f : ℝ → ℝ) (p D δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in 𝓝[>] 0, |f x - D*x^p| ≤ C*x^p*x^δ

theorem rpow_local {s p : ℝ} (hs : |s| ≤ 1/2) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    |(1+s)^p - (1+p*s)| ≤ 2*s^2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  have hf : -1 ≤ s := by linarith
  have hb := rpow_one_add_le_one_add_mul_self hf hp hp'
  have hc := rpow_one_add_le_one_add_mul_self hf (sub_nonneg.mpr hp') (sub_le_self 1 hp)
  have he := mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg (by linarith : 0 ≤ 1+s) p)
  rw [← Real.rpow_add (by linarith : 0 < 1+s),add_sub_cancel,Real.rpow_one] at he
  rw [abs_of_nonpos (sub_nonpos.mpr hb)]
  have h₁ : 1/2 ≤ 1+(1-p)*s := by
    nlinarith [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hp')]
  have h₂ : p*(1-p)*s^2 ≤ 1*s^2 :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg p]) (sq_nonneg _)
  linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hb)]

private theorem pow_shift {s p : ℝ} (hs : |s| ≤ 1/2) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    (1+s)^p ≤ 2 := by
  have ha := abs_le.mp hs
  have hb := rpow_one_add_le_one_add_mul_self (show -1 ≤ s by linarith [ha.1]) hp hp'
  nlinarith [ha.2]

private theorem variation {f : ℝ → ℝ} {D C p δ x s : ℝ}
    (hD : 0 < D) (hC : 0 < C) (hp : 0 < p) (hp' : p ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hx : 0 < x) (hs : |s| ≤ 1/2) (hs' : s^2 = x^δ)
    (hf : |f x - D*x^p| ≤ C*x^p*x^δ)
    (hg : |f (x*(1+s)) - D*(x*(1+s))^p| ≤ C*(x*(1+s))^p*(x*(1+s))^δ) :
    |f (x*(1+s))-f x - D*p*x^p*s| ≤ (2*D+5*C)*x^p*x^δ := by
  have hy : 0 ≤ 1+s := by linarith [(abs_le.mp hs).1]
  rw [mul_rpow hx.le hy, mul_rpow hx.le hy] at hg
  have h₁ : |f (x*(1+s))-D*(x^p*(1+s)^p)| ≤ C*(x^p*2)*(x^δ*2) := by
    refine hg.trans ?_
    have h₁ := pow_shift hs hp.le hp'
    have h₂ := pow_shift hs hd.le hd'
    gcongr
  have h₂ := abs_le.mp (rpow_local hs hp.le hp')
  have hu := mul_le_mul_of_nonneg_left h₂.2 (show 0 ≤ D*x^p by positivity)
  have hl := mul_le_mul_of_nonneg_left h₂.1 (show 0 ≤ D*x^p by positivity)
  rw [hs'] at hu hl
  rw [abs_le] at hf h₁ ⊢
  constructor <;> linarith [h₁.1,h₁.2,hf.1,hf.2]

theorem PowerApprox.differences {f : ℝ → ℝ} {D p δ : ℝ} (hf : PowerApprox f p D δ)
    (hD : 0 < D) (hp : 0 < p) (hp' : p ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in 𝓝[>] 0,
      let r := x^(δ/2)
      0 < x ∧ x < 1/4 ∧ 0 < r ∧ r ≤ 1/2 ∧
      |f (x+x*r)-f x-D*p*x^p*r| ≤ K*x^p*r^2 ∧
      |f x-f (x-x*r)-D*p*x^p*r| ≤ K*x^p*r^2 := by
  obtain ⟨C,hC,hc⟩ := hf
  refine ⟨2*D+5*C,by positivity,?_⟩
  let r := fun x : ℝ ↦ x^(δ/2)
  have hx : Tendsto (fun x : ℝ ↦ x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto r (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow (by positivity : δ/2 ≠ 0)] using
      hx.rpow_const (Or.inr (by positivity : 0 ≤ δ/2))
  have hi : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x ∧ r x ≤ 1/2 :=
    Eventually.and self_mem_nhdsWithin (hr.eventually_le_const (by norm_num))
  have ht : Tendsto (fun x ↦ x*(1+r x)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hx.mul (hr.const_add 1),?_⟩
    filter_upwards [hi] with x hx'
    have := hx'.1
    change 0 < x*(1+x^(δ/2))
    positivity
  have hu : Tendsto (fun x ↦ x*(1+-r x)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hx.mul (hr.neg.const_add 1),?_⟩
    filter_upwards [hi] with x hx'
    exact mul_pos hx'.1 (by linarith [hx'.2])
  filter_upwards [hi,hx.eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    hc,ht.eventually hc,hu.eventually hc] with x hx' hsmall h₀ h₁ h₂
  have hrx : 0 < r x := Real.rpow_pos_of_pos hx'.1 _
  have hs : (r x)^2 = x^δ := by
    rw [sq,show r x = x^(δ/2) by rfl,← Real.rpow_add hx'.1,add_halves]
  refine ⟨hx'.1,hsmall,hrx,hx'.2,?_,?_⟩
  · have h := variation hD hC hp hp' hd hd' hx'.1
      (show |r x| ≤ 1/2 by rw [abs_of_pos hrx]; exact hx'.2) hs h₀ h₁
    rw [mul_add,mul_one,← hs] at h
    exact h
  · have h := variation hD hC hp hp' hd hd' hx'.1
      (show |-r x| ≤ 1/2 by rw [abs_neg,abs_of_pos hrx]; exact hx'.2)
      (by rw [neg_sq,hs]) h₀ h₂
    rw [mul_add,mul_one,mul_neg,← sub_eq_add_neg,← hs,← abs_neg] at h
    change |f x - f (x-x*r x) - D*p*x^p*r x| ≤ _
    convert h using 2
    ring

#print axioms PowerApprox.differences
end
end KiwiLean.P4e
