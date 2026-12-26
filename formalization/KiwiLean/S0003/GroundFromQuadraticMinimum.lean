import KiwiLean.S0003.GroundGap
import Mathlib.Tactic.Ring

namespace KiwiLean.S0003
open scoped RealInnerProductSpace
noncomputable section

/-- A nonnegative real polynomial with vanishing constant term has zero
linear coefficient. This is the exact variational first variation. -/
theorem linear_term_zero_of_nonnegative_quadratic (a b : ℝ)
    (ha : 0≤a) (h : ∀ t : ℝ, 0≤a*t^2+b*t) : b=0 := by
  by_cases ha0 : a=0
  · have H := h (-b)
    rw [ha0,zero_mul,zero_add] at H
    nlinarith
  · have hap : 0<a := lt_of_le_of_ne ha (Ne.symm ha0)
    have H := h (-b/(2*a))
    have E : a*(-b/(2*a))^2+b*(-b/(2*a)) = -(b^2)/(4*a) := by
      field_simp
      ring
    rw [E] at H
    have H' := (le_div_iff₀ (show 0<4*a by positivity)).mp H
    nlinarith

namespace Rayleigh
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Every admissible vector has energy at least the genuine quotient infimum
times its squared mass, including the zero vector. -/
theorem bottom_mul_norm_le (Q : Form F) (K : Submodule ℝ F) {f : F}
    (hf : f∈K) : bottom Q K*‖f‖^2≤Q.energy f := by
  by_cases h : ‖f‖=0
  · simp [h,Q.nn]
  · have H : 0<‖f‖^2 := sq_pos_of_ne_zero h
    have hb : bottom Q K≤Q.energy f/‖f‖^2 := by
      refine csInf_le ⟨0,?_⟩ ⟨f,hf,H,rfl⟩
      rintro _ ⟨g,_,hg,rfl⟩
      exact div_nonneg (Q.nn g) hg.le
    exact (le_div_iff₀ H).mp hb

/-- No eigenbasis or generator is assumed: a genuine attained Rayleigh
minimum with the actual polarization identity yields the full Ground.weak
expansion used by the separation argument. -/
def ground_of_quadratic_minimum (Q : Form F) (K : Submodule ℝ F) (φ : F)
    (hφ : φ∈K) (hmass : ‖φ‖^2=Q.V)
    (hfirst : Q.energy φ=bottom Q K*Q.V)
    (hquad : ∀ f∈K,∀ g∈K,∀ t : ℝ,Q.energy (f+t • g)=
      Q.energy f+t*(Q.energy (f+g)-Q.energy f-Q.energy g)+t^2*Q.energy g)
    (hmean : ∀ f,⟪Q.one,f⟫=Q.V*Q.mean f) : Ground Q K where
  φ := φ
  trace := hφ
  mass := hmass
  first := hfirst
  weak := by
    intro f hf t
    let rate := bottom Q K
    have ha : 0≤Q.energy f-rate*‖f‖^2 := sub_nonneg.mpr (bottom_mul_norm_le Q K hf)
    let b := Q.energy (φ+f)-Q.energy φ-Q.energy f-2*rate*⟪φ,f⟫
    have H (s : ℝ) : 0≤(Q.energy f-rate*‖f‖^2)*s^2+b*s := by
      have hb := bottom_mul_norm_le Q K (K.add_mem hφ (K.smul_mem s hf))
      rw [hquad φ hφ f hf s,norm_add_sq_real,real_inner_smul_right,
        norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hmass,hfirst] at hb
      unfold b rate
      rw [hfirst]
      nlinarith only [hb]
    have hz := linear_term_zero_of_nonnegative_quadratic _ _ ha H
    have hb : Q.energy (f+φ)-Q.energy f-Q.energy φ=2*rate*⟪f,φ⟫ := by
      unfold b at hz
      rw [add_comm φ f,real_inner_comm f φ] at hz
      linarith
    rw [hquad f hf φ hφ t,hb]
    unfold rate
    ring
  inner_mean := hmean

#print axioms linear_term_zero_of_nonnegative_quadratic
#print axioms ground_of_quadratic_minimum
end Rayleigh
end
end KiwiLean.S0003
