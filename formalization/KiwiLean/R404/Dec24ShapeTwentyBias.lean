import KiwiLean.R404.Dec24UniformBiasExtraction
/-! Ordinary uniform estimates remain uniform after a fixed factor of twenty
in the real observation radius. No measurability of a chosen bad bias. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter OrdinaryArms
open scoped Topology
theorem twenty_floor_test {Λ:ℝ} (lp:0<Λ) {Test:ℕ→Bias→Prop}
    (all:∀p:ℝ→Bias,(∀ᶠ u in atTop, |(p u:ℝ)-1/2|≤(Λ*(20:ℝ)^(3/4:ℝ))*u^(-(3/4:ℝ)))→∀ᶠ u in atTop,
      ∀s:ℕ,0<s→((4*s:ℕ):ℝ)≤u→Test s (p u)):
    ∀ᶠ R:ℝ in atTop,∀p:Bias, |(p:ℝ)-1/2| * R^(3/4:ℝ)≤Λ → Test (5*⌊R⌋₊) p:=by
  let L:=Λ*(20:ℝ)^(3/4:ℝ)
  let Cond:=fun (u:ℝ)(p:Bias)=>|(p:ℝ)-1/2|≤L*u^(-(3/4:ℝ))
  have base:∀ᶠ u:ℝ in atTop,Cond u KiwiLean.R398.Arm.critical:=by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u up
    change |(1/2:ℝ)-1/2|≤L*u^(-(3/4:ℝ));rw [sub_self,abs_zero]
    exact mul_nonneg (by dsimp [L];positivity) (Real.rpow_nonneg up.le _)
  let T:=fun (u:ℝ)(p:Bias)=>∀s:ℕ,0<s→((4*s:ℕ):ℝ)≤u→Test s p
  have data:∀ᶠ u in atTop,∀p:Bias,Cond u p→T u p:=
    diagonal_uniform KiwiLean.R398.Arm.critical base (fun f good=>all f good)
  obtain ⟨U,hu⟩:=eventually_atTop.mp data
  filter_upwards [eventually_ge_atTop (max 2 U)] with R Rmin p band
  have two:2≤R:=(le_max_left _ _).trans Rmin
  have r0:0<R:=by linarith
  have uu:U≤20*R:=by have J:U≤R:=(le_max_right _ _).trans Rmin;linarith
  have hb:|(p:ℝ)-1/2|≤L*(20*R)^(-(3/4:ℝ)):=by
    have rr:=Real.rpow_pos_of_pos r0 (3/4:ℝ)
    have I:|(p:ℝ)-1/2|≤Λ/R^(3/4:ℝ):=(le_div_iff₀ rr).mpr band
    rw [Real.rpow_neg (by positivity),←div_eq_mul_inv,Real.mul_rpow (by norm_num) r0.le]
    dsimp [L];rwa [mul_comm Λ,mul_div_mul_left _ _ (by positivity:(20:ℝ)^(3/4:ℝ)≠0)]
  have hp:0<⌊R⌋₊:=Nat.floor_pos.mpr (by linarith)
  have Hle:(⌊R⌋₊:ℝ)≤R:=Nat.floor_le r0.le
  exact hu (20*R) uu p hb _ (by omega) (by push_cast;linarith)
#print axioms twenty_floor_test
end KiwiLean.R404.Triangular.Shape
