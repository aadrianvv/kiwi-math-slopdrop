import KiwiLean.P4e.PowerVariation

/-! Conversion from endpoint CDF estimates to density estimates for
nondecreasing z · f(z). At opposite endpoints the secants switch roles. -/
namespace KiwiLean.P4e
open Filter Set Real
open scoped Topology
noncomputable section

def BetweenFlux (w x r z M N : ℝ) : Prop :=
  (w-x*r)*M ≤ w*z*r ∧ w*z*r ≤ (w+x*r)*N

private theorem squeeze {w x r z E J M N : ℝ} (hx : 0 < x) (hw : x ≤ w)
    (hr : 0 < r) (hr' : r ≤ 1) (he : 0 ≤ E) (hj : 0 ≤ J)
    (hM : |M-E*r| ≤ J*r^2) (hN : |N-E*r| ≤ J*r^2)
    (hf : BetweenFlux w x r z M N) :
    |z-E| ≤ (E+2*J)*r := by
  have hw₀ := hx.trans_le hw
  have hxw : x*r ≤ w := (mul_le_of_le_one_right hx.le hr').trans hw
  have h₁ : (w-x*r)*(E-J*r) ≤ w*z := by
    apply (mul_le_mul_iff_left₀ hr).mp
    have hu := mul_le_mul_of_nonneg_left
      (show (E-J*r)*r ≤ M by linarith [(abs_le.mp hM).1]) (sub_nonneg.mpr hxw)
    rw [mul_assoc]
    exact hu.trans hf.1
  have h₂ : w*z ≤ (w+x*r)*(E+J*r) := by
    apply (mul_le_mul_iff_left₀ hr).mp
    have hu := mul_le_mul_of_nonneg_left
      (show N ≤ (E+J*r)*r by linarith [(abs_le.mp hN).2])
      (show 0 ≤ w+x*r by positivity)
    rw [mul_assoc (w+x*r)]
    exact hf.2.trans hu
  have h₃ := mul_le_mul_of_nonneg_right hw (show 0 ≤ E*r by positivity)
  have h₄ := mul_le_mul_of_nonneg_right hxw (show 0 ≤ J*r by positivity)
  rw [abs_le]
  constructor
  · apply (mul_le_mul_iff_right₀ hw₀).mp
    linarith [show 0 ≤ x*J*r^2 by positivity, show 0 ≤ w*J*r by positivity]
  · apply (mul_le_mul_iff_right₀ hw₀).mp
    linarith

def RelativePower (g : ℝ → ℝ) (p D δ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in 𝓝[>] 0,
    |g x / (D*x^p) - 1| ≤ C * x^δ

theorem PowerApprox.density {f g : ℝ → ℝ} {D p δ : ℝ} (hf : PowerApprox f p D δ)
    (hD : 0 < D) (hp : 0 < p) (hp' : p ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hg : ∀ x r : ℝ, 0 < x → x < 1/4 → 0 < r → r ≤ 1/2 →
      ∃ w, x ≤ w ∧
        (BetweenFlux w x r (x*g x) (f (x+x*r)-f x) (f x-f (x-x*r)) ∨
         BetweenFlux w x r (x*g x) (f x-f (x-x*r)) (f (x+x*r)-f x))) :
    RelativePower g (p-1) (p*D) (δ/2) := by
  obtain ⟨K,hK,hl⟩ := hf.differences hD hp hp' hd hd'
  refine ⟨(D*p+2*K)/(p*D), by positivity, ?_⟩
  filter_upwards [hl] with x h
  let r := x^(δ/2)
  obtain ⟨hx,hx',hr,hr',h₁,h₂⟩ := h
  obtain ⟨w,hw,hg'⟩ := hg x r hx hx' hr hr'
  have he : 0 ≤ D*p*x^p := by positivity
  have hj : 0 ≤ K*x^p := by positivity
  have hq : |x*g x-D*p*x^p| ≤ (D*p*x^p+2*(K*x^p))*r :=
    hg'.elim (squeeze hx hw hr (by linarith) he hj h₁ h₂)
      (squeeze hx hw hr (by linarith) he hj h₂ h₁)
  have ha : g x / (p*D*x^(p-1)) - 1 = (x*g x-D*p*x^p)/(D*p*x^p) := by
    rw [Real.rpow_sub hx,Real.rpow_one]
    field_simp
  rw [ha,abs_div,abs_of_pos (by positivity : 0 < D*p*x^p),div_le_iff₀ (by positivity)]
  refine hq.trans (le_of_eq ?_)
  change _ = (D*p+2*K)/(p*D)*r*(D*p*x^p)
  field_simp

#print axioms PowerApprox.density
end
end KiwiLean.P4e
