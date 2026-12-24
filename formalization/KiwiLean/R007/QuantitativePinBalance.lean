import KiwiLean.R007.WindowLimit
/-! Balance a uniform linear small-pin bias against the inverse-linear spectral strip cost. Both error estimates must hold simultaneously in the width; no unjustified substitution of a moving width into a pointwise limit is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set Filter Real
open scoped Topology

theorem quantitative_pin_balance {Z : ℝ → ℝ} {B : ℝ → ℝ → ℝ} {b : ℝ → ℝ} {C M K δ : ℝ}
    (hδ : 0<δ) (lim : Tendsto Z atTop (𝓝 C))
    (fixedBox : ∀ e∈Ioc (0:ℝ) 1,Tendsto (B e) atTop (𝓝 (b e)))
    (bias : ∀ᶠ t in atTop,∀ e∈Ioc (0:ℝ) 1, |Z t-B e t|≤M*e)
    (spectral : ∀ᶠ t in atTop,∀ e∈Ioc (0:ℝ) 1, |B e t-b e|≤K*exp (-δ*t)/e) :
    ∀ᶠ t in atTop, |Z t-C|≤(2*M+K)*exp (-δ*t/2) := by
  have ref (e : ℝ) (he : e∈Ioc (0:ℝ) 1) : |C-b e|≤M*e :=
    le_of_tendsto_of_tendsto (lim.sub (fixedBox e he)).abs tendsto_const_nhds
      (bias.mono fun _ h => h e he)
  filter_upwards [bias,spectral,eventually_ge_atTop (0:ℝ)] with t bs sp ht
  let e := exp (-δ*t/2)
  have he : e∈Ioc (0:ℝ) 1 := ⟨exp_pos _,exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) ht) (by norm_num))⟩
  have sq : exp (-δ*t)=e*e := by rw [←exp_add]; congr 1;ring
  have parts : |B e t-b e|≤K*e := by
    have H:=sp e he
    rw [sq] at H
    exact H.trans_eq (by field_simp [he.1.ne'])
  have left := bs e he
  have right := ref e he
  rw [abs_sub_comm C (b e)] at right
  calc
    |Z t-C| = |(Z t-B e t)+(B e t-b e)+(b e-C)| := by congr 1;ring
    _ ≤ |Z t-B e t|+|B e t-b e|+|b e-C| :=
      (abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)
    _ ≤ (2*M+K)*e := by linarith only [left,parts,right]
#print axioms quantitative_pin_balance
end KiwiLean.R007.Gaussian
