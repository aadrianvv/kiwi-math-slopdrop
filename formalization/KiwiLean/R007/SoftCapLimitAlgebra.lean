import KiwiLean.R007.MarkedPinLimit
/-! A stable two-cutoff squeezing principle. The estimates are uniform
under a nonvanishing survival normalization. The error stays additive;
there is no division by a potentially null approximate cap mass. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set Filter Real
open scoped Topology

theorem soft_cap_limit_algebra {Z : ℝ→ℝ} {A B : ℕ→ℝ→ℝ} {b : ℕ→ℝ} {tail pin : ℕ→ℝ} {M : ℝ}
    (hb : 0≤b 0) (hg : ∀ n,Tendsto (B n) atTop (𝓝 (b n))) (hM : ∀ᶠ t in atTop,Z t≤M)
    (ht : Tendsto tail atTop (𝓝 1)) (hp : Tendsto pin atTop (𝓝 0))
    (h1 : ∀n,1≤tail n) (h2 : ∀n,0≤pin n)
    (assum : ∀n,∀ᶠ t in atTop, A n t≤Z t ∧ Z t≤tail n*A n t ∧ 0≤A n t-B n t ∧ A n t-B n t≤pin n*A n t) :
    ∃ c:ℝ,Tendsto Z atTop (𝓝 c) ∧ Tendsto b atTop (𝓝 c) := by
  let r := fun n => ((tail n-1)+pin n)*M
  have err : Tendsto r atTop (𝓝 0) := by
    simpa only [r,sub_self,zero_add,zero_mul] using ((ht.sub_const 1).add hp).mul_const M
  apply marked_pin_limit hb err hg
  intro n
  filter_upwards [hM,assum n] with t m a
  have u := a.1.trans m
  have v := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr (h1 n))
  have w := mul_le_mul_of_nonneg_left u (h2 n)
  have diff : Z t-A n t≤(tail n-1)*A n t := by linarith only [a.2.1]
  refine ⟨(sub_nonneg.mp a.2.2.1).trans a.1,?_⟩
  dsimp [r];linarith only [diff,v,w,a.2.2.2]
#print axioms soft_cap_limit_algebra
end KiwiLean.R007.Gaussian
