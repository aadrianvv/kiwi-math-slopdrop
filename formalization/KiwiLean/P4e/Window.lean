import KiwiLean.P4e.GaussianWindow

/-! Uniform bounds for the regression coefficient on [1-x,1].
Monotonicity of powers avoids a Taylor estimate at the moving endpoint. -/
namespace KiwiLean.P4e
open scoped unitInterval
noncomputable section

structure Window where
  H : ℝ
  x : ℝ
  pos : 0 < H
  lt : H < 1
  xpos : 0 < x
  xlt : x < 1
  small : x ^ min H (1-H) ≤ 1/8

namespace Window
variable (w : Window)

def scale := w.x ^ w.H
def sigma := (1-w.x) ^ w.H
def rho := w.x ^ min w.H (1-w.H)

theorem scale_pos : 0 < w.scale := Real.rpow_pos_of_pos w.xpos _
theorem sigma_pos : 0 < w.sigma := Real.rpow_pos_of_pos (sub_pos.mpr w.xlt) _
theorem rho_pos : 0 < w.rho := Real.rpow_pos_of_pos w.xpos _
theorem rho_le : w.rho ≤ 1/8 := w.small

theorem scale_le : w.scale ≤ w.rho :=
  Real.rpow_le_rpow_of_exponent_ge w.xpos w.xlt.le (min_le_left _ _)

theorem x_le : w.x ≤ w.rho := by
  have h := Real.rpow_le_rpow_of_exponent_ge w.xpos w.xlt.le
    ((min_le_left w.H (1-w.H)).trans w.lt.le)
  rwa [Real.rpow_one] at h

theorem sigma_lower : 1 - w.x ≤ w.sigma := by
  have h := Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr w.xlt)
    (sub_le_self 1 w.xpos.le) w.lt.le
  rwa [Real.rpow_one] at h

theorem sigma_le : w.sigma ≤ 1 :=
  Real.rpow_le_one (sub_pos.mpr w.xlt).le (sub_le_self 1 w.xpos.le) w.pos.le

theorem x_le_product : w.x ≤ w.rho * w.scale := by
  have h : w.x ^ (1-w.H) ≤ w.rho :=
    Real.rpow_le_rpow_of_exponent_ge w.xpos w.xlt.le (min_le_right _ _)
  have := mul_le_mul_of_nonneg_right h w.scale_pos.le
  unfold scale at *
  rwa [← Real.rpow_add w.xpos, sub_add_cancel, Real.rpow_one] at this

theorem sq_power {y : ℝ} (hy : 0 ≤ y) : y^(2*w.H) = (y^w.H)^2 := by
  rw [two_mul,Real.rpow_add_of_nonneg hy w.pos.le w.pos.le,pow_two]

def initial : I := ⟨1-w.x,(sub_pos.mpr w.xlt).le,sub_le_self _ w.xpos.le⟩

def glide : C(I,I) :=
  ⟨fun z ↦ ⟨1-w.x + w.x*z, by
    constructor
    · exact add_nonneg (sub_pos.mpr w.xlt).le (mul_nonneg w.xpos.le z.2.1)
    · linarith [mul_le_mul_of_nonneg_left z.2.2 w.xpos.le]⟩, by fun_prop⟩

theorem initial_le (z : I) : 1-w.x ≤ (w.glide z : ℝ) :=
  le_add_of_nonneg_right (mul_nonneg w.xpos.le z.2.1)

theorem power_gap (z : I) :
    (w.glide z : ℝ)^(2*w.H) - w.sigma^2 ∈ Set.Icc (0:ℝ) (2*w.x) := by
  have hpow : 0 ≤ 2*w.H := by linarith [w.pos]
  have hb : (1-w.x)^(2*w.H) = w.sigma^2 := w.sq_power (sub_pos.mpr w.xlt).le
  constructor
  · rw [← hb]
    exact sub_nonneg.mpr (Real.rpow_le_rpow (sub_pos.mpr w.xlt).le (w.initial_le z) hpow)
  · have h := Real.rpow_le_one (w.glide z).2.1 (w.glide z).2.2 hpow
    have hs := pow_le_pow_left₀ (sub_pos.mpr w.xlt).le w.sigma_lower 2
    nlinarith [sq_nonneg w.x]

def reg : Trajectory :=
  ⟨fun z ↦ ((w.glide z : ℝ)^(2*w.H) - w.sigma^2 - (w.x*z)^(2*w.H)) /
    (2*w.sigma*w.scale), by
    have : 0 ≤ 2*w.H := by linarith [w.pos]
    fun_prop⟩

theorem reg_le (z : I) : |w.reg z| ≤ 3*w.rho := by
  have hh : 0 ≤ 2*w.H := by linarith [w.pos]
  have hxz := mul_nonneg w.xpos.le z.2.1
  have hz : (w.x*z)^(2*w.H) ≤ w.scale^2 := by
    have h := Real.rpow_le_rpow hxz (mul_le_of_le_one_right w.xpos.le z.2.2) hh
    rwa [w.sq_power w.xpos.le] at h
  have hp := w.sigma_pos
  have hu := w.scale_pos
  have hs : 1 ≤ 2*w.sigma := by linarith [w.sigma_lower,w.x_le,w.rho_le]
  have ha := w.power_gap z
  have he : |(w.glide z : ℝ)^(2*w.H) - w.sigma^2 - (w.x*z)^(2*w.H)| ≤
      3*w.rho*w.scale := by
    rw [abs_sub_le_iff]
    have h1 := mul_le_mul_of_nonneg_right w.scale_le hu.le
    constructor
    · linarith [ha.2,w.x_le_product,Real.rpow_nonneg hxz (2*w.H),mul_nonneg w.rho_pos.le hu.le]
    · nlinarith [ha.1,mul_nonneg w.rho_pos.le hu.le]
  change |((w.glide z : ℝ)^(2*w.H) - w.sigma^2 - (w.x*z)^(2*w.H)) /
    (2*w.sigma*w.scale)| ≤ _
  rw [abs_div,abs_of_pos (by positivity : 0 < 2*w.sigma*w.scale),div_le_iff₀ (by positivity)]
  exact he.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hu.le hs)
    (by have := w.rho_pos; positivity))

def denom : Trajectory := ⟨fun z ↦ w.sigma + w.scale * w.reg z, by fun_prop⟩

theorem denom_gap (z : I) : |1-w.denom z| ≤ 4*w.rho := by
  have h : |w.scale * w.reg z| ≤ 3*w.rho := by
    rw [abs_mul,abs_of_pos w.scale_pos]
    exact (mul_le_of_le_one_left (abs_nonneg _) (w.scale_le.trans (w.rho_le.trans
      (by norm_num)))).trans (w.reg_le z)
  change |1-(w.sigma+w.scale*w.reg z)| ≤ _
  rw [abs_le]
  rw [abs_le] at h
  constructor <;> linarith [w.sigma_lower,w.sigma_le,w.x_le,w.rho_pos]

theorem denom_lower (z : I) : 1/2 ≤ w.denom z := by
  linarith [(abs_le.mp (w.denom_gap z)).2,w.rho_le]

#print axioms reg_le
#print axioms denom_lower
end Window
end
end KiwiLean.P4e
