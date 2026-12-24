import KiwiLean.R404.Dec24ShapeLocalScale
/-! The integer-scale mass and one-arm comparisons at floor R, with a
fixed mass threshold independent of the bias and the real scale R. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory
open scoped ENNReal Topology
theorem one_scale_local_and_arm {t:ℕ}{K k shield q a b c₃ δ Λ:ℝ} 
    (ti:20≤t)(Kp:0≤K)(kp:0<k)(Q:0<q)(Q1:q≤1)(ap:0<a)(bp:0<b)(cp:0<c₃)(δp:0<δ)
    (win:∀ᶠ R:ℝ in atTop,∀p:Set.Icc (0:ℝ) 1, |(p:ℝ)-1/2| * R^(3/4:ℝ)≤Λ →
      FisherPublishedInputs (5*⌊R⌋₊) t p K k shield q a b c₃):
    ∃mass:ℝ,0<mass ∧ ∃D:ℝ,0≤D ∧ ∀ᶠ R:ℝ in atTop,∀p:Set.Icc (0:ℝ) 1, |(p:ℝ)-1/2| * R^(3/4:ℝ)≤Λ →
      0<⌊R⌋₊ ∧ (siteLaw p).real (annularLight (5*⌊R⌋₊) ⌈mass*(⌊R⌋₊:ℝ)^volumeExponent⌉₊)≤δ ∧
        (siteLaw p).real (fullPlaneArm 0 ⌊R⌋₊)≤D*R^(-armExponent):=by
  obtain ⟨mass,mp,H₀,hm⟩:=local_mass_at_fixed_radius (cShield:=shield) ti Kp kp Q Q1 ap bp cp δp
  refine ⟨mass,mp,K*2^armExponent,by positivity,?_⟩
  filter_upwards [win,eventually_ge_atTop (max 2 (H₀:ℝ))] with R rwnd lo p band
  let H:=⌊R⌋₊
  have two:2≤R:=(le_max_left _ _).trans lo
  have r0:0<R:=by linarith
  have hp:0<H:=Nat.floor_pos.mpr (by linarith)
  have h0:H₀≤H:=Nat.le_floor ((le_max_right _ _).trans lo)
  have fisher:=rwnd p band
  refine ⟨hp,hm _ h0 p fisher,?_⟩
  rw [origin_fullPlaneArm_eq_radius hp]
  have hpow:(H:ℝ)^(-armExponent)≤(R/2)^(-armExponent):=by
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by norm_num [armExponent])
    have upper:=Nat.lt_floor_add_one R
    dsimp [H]
    linarith
  have expand:(R/2)^(-armExponent)=2^armExponent*R^(-armExponent):=by
    rw [Real.div_rpow r0.le (by norm_num),Real.rpow_neg (by norm_num:(0:ℝ)≤2),div_inv_eq_mul,mul_comm]
  exact (fisher.arm_upper H hp (by omega)).trans (by
    rw [mul_assoc,←expand];exact mul_le_mul_of_nonneg_left hpow Kp)
#print axioms one_scale_local_and_arm
end KiwiLean.R404.Triangular.Shape
