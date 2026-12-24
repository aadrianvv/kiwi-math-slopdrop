import KiwiLean.S0005.ModeMoments

/-! S0005. The diagonal second moments bound all mixed moments
needed in the extraction. The constants for these estimates can
be chosen independently of the angular frequencies. -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory
set_option autoImplicit false

namespace Mode

def cap (p q : ℕ) : ℝ := (2*p+2 : ℝ)*(2*q+2)+1
def radial (p : ℕ) : Mode := ⟨p,0⟩

theorem cap_pos (p q : ℕ) : 0 < cap p q := by unfold cap; positivity

theorem radial_H (p : ℕ) (z : ℂ) : (radial p).H z = (‖z‖ : ℂ)^(2*p) := by
  simp [radial,H,harmonic]

theorem mixed_le (i j : Mode) : |i.mixed j| ≤ cap i.p j.p * i.scale := by
  rw [mixed,abs_div,abs_of_pos j.scale_pos,div_le_iff₀ j.scale_pos]
  have pos : 0 ≤ (2*(i.p:ℝ)+2)*(2*(j.p:ℝ)+2) := by positivity
  have h : 1 ≤ i.scale*j.scale := one_le_mul_of_one_le_of_one_le i.one_le_scale j.one_le_scale
  rw [grad]
  refine (abs_sub ..).trans ?_
  rw [abs_of_nonneg pos,abs_mul,cap,mul_assoc,add_mul _ 1,one_mul]
  exact add_le_add (le_mul_of_one_le_right pos h)
    (mul_le_mul i.abs_le_scale j.abs_le_scale (abs_nonneg _) i.scale_pos.le)

theorem link_le (i j : Mode) : |i.link j| ≤ cap i.p j.p := by
  rw [link,mul_comm,←div_div,abs_div,abs_of_pos i.scale_pos,
    div_le_iff₀ i.scale_pos]
  exact mixed_le i j

end Mode

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {o : Observations Ω}

namespace Observations

def radialMoment (o : Observations Ω) (μ : Measure Ω) (p : ℕ) :=
  ∫ ω, ‖o.Z ω‖ ^ (2*p) ∂μ

def diagonal (o : Observations Ω) (μ : Measure Ω) (p : ℕ) (i : Mode) :=
  ∫ ω, ‖o.Z ω‖ ^ (2*p) * ‖o.M i ω‖^2 ∂μ

omit [IsProbabilityMeasure μ] in
theorem radialMoment_nonneg (p : ℕ) : 0 ≤ o.radialMoment μ p :=
  integral_nonneg (fun _ => by positivity)

omit [IsProbabilityMeasure μ] in
theorem diagonal_nonneg (p : ℕ) (i : Mode) : 0 ≤ o.diagonal μ p i :=
  integral_nonneg (fun _ => by positivity)

end Observations

namespace Regular
variable (h : Regular μ o)
include h

theorem radial_int (p : ℕ) : Integrable (fun ω => ‖o.Z ω‖ ^ (2*p)) μ := by
  have g := ((h.terminal (Mode.radial p)).integrable (by norm_num)).norm
  exact g.congr (by filter_upwards [h.nonzero] with ω nz; exact Mode.H_norm _ nz)

theorem diagonal_int (p : ℕ) (i : Mode) :
    Integrable (fun ω => ‖o.Z ω‖ ^ (2*p) * ‖o.M i ω‖^2) μ := by
  have g := (h.second_int (Mode.radial p) i i).norm
  apply g.congr
  filter_upwards [h.nonzero] with ω nz
  rw [norm_mul,norm_mul,Observations.A,Mode.H_norm _ nz,mul_assoc,sq]
  rfl

omit [IsProbabilityMeasure μ] in
theorem diagonal_eq (p : ℕ) (i : Mode) :
    o.diagonal μ p i = ‖o.second μ (Mode.radial p) i i.bar‖ := by
  have eq : o.second μ (Mode.radial p) i i.bar = (o.diagonal μ p i : ℂ) := by
    rw [Observations.second,Observations.diagonal,←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [h.M_bar i] with ω hi
    rw [hi,mul_assoc,Complex.star_def,Complex.mul_conj,Observations.A,Mode.radial_H,
      Complex.sq_norm,Complex.ofReal_mul,Complex.ofReal_pow]
  rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Observations.diagonal_nonneg ..)]

omit [IsProbabilityMeasure μ] in
theorem mean_le (a : Mode) : ‖o.mean μ a‖ ≤ o.radialMoment μ a.p := by
  apply (norm_integral_le_integral_norm ..).trans_eq
  apply integral_congr_ae
  filter_upwards [h.nonzero] with ω nz
  exact a.H_norm nz

theorem first_le (a i : Mode) : ‖o.first μ a i‖ ≤
    o.radialMoment μ (a.p+a.p) + o.diagonal μ 0 i := by
  refine (norm_integral_le_integral_norm ..).trans ?_
  rw [Observations.radialMoment,Observations.diagonal,←integral_add
    (h.radial_int _) (h.diagonal_int _ _)]
  have l := (h.terminal a).mono_exponent (by norm_num : (2 : ENNReal) ≤ 4)
  have r := (h.M_mem i).mono_exponent (by norm_num : (2 : ENNReal) ≤ 4)
  apply integral_mono_ae (l.integrable_mul r).norm ((h.radial_int _).add (h.diagonal_int _ _))
  filter_upwards [h.nonzero] with ω nz
  rw [Pi.add_apply,Pi.mul_apply,norm_mul,Observations.A,Mode.H_norm _ nz,mul_zero,pow_zero,one_mul,
    Nat.mul_add,pow_add]
  nlinarith [sq_nonneg (‖o.Z ω‖^(2*a.p) - ‖o.M i ω‖)]

theorem second_le (a i j : Mode) : ‖o.second μ a i j‖ ≤
    o.diagonal μ a.p i + o.diagonal μ a.p j := by
  refine (norm_integral_le_integral_norm ..).trans ?_
  rw [Observations.diagonal,Observations.diagonal,←integral_add
    (h.diagonal_int _ _) (h.diagonal_int _ _)]
  apply integral_mono_ae (h.second_int a i j).norm ((h.diagonal_int _ _).add (h.diagonal_int _ _))
  filter_upwards [h.nonzero] with ω nz
  rw [Pi.add_apply,norm_mul,norm_mul,Observations.A,Mode.H_norm _ nz,mul_assoc,←mul_add]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖o.M i ω‖ - ‖o.M j ω‖)])
    (by positivity)

end Regular

#print axioms Regular.second_le
end KiwiLean.S0005
