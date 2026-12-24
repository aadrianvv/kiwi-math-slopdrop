import KiwiLean.S0005.Determination

/-! S0005. The even radial moments and integer angular frequencies
determine the law of a planar point on any compact set. -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory BoundedContinuousFunction
set_option autoImplicit false

def radial (z : ℂ) : ℂ := (‖z‖ : ℂ)*z

theorem radial_inj : Function.Injective radial := by
  intro z w eq
  have v := congrArg norm eq
  simp [radial] at v
  have e : ‖z‖ = ‖w‖ := by nlinarith [norm_nonneg z,norm_nonneg w]
  by_cases hz : z = 0
  · rw [hz,norm_zero,eq_comm,norm_eq_zero] at e
    exact hz.trans e.symm
  unfold radial at eq
  rw [← e] at eq
  exact mul_left_cancel₀ (by exact_mod_cast norm_ne_zero_iff.mpr hz : (‖z‖ : ℂ) ≠ 0) eq

theorem radial_monomial (p q : ℕ) (z : ℂ) :
    radial z ^ p * star (radial z) ^ q = harmonic (2*(p+q)) ((p:ℤ)-q) z := by
  by_cases h : z = 0
  · subst z
    by_cases hp : p = 0
    · by_cases hq : q = 0
      · simp [hp,hq,harmonic]
      simp [hp,hq,radial,harmonic]
    simp [hp,radial,harmonic]
  have en : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  have unit : z / (‖z‖ : ℂ) ≠ 0 := div_ne_zero h en
  have e : radial z = harmonic 2 1 z := by
    rw [harmonic,zpow_one,radial]
    field_simp
  rw [e,harmonic_conj,harmonic,harmonic,harmonic,zpow_one,zpow_neg,zpow_one,
    zpow_sub₀ unit,zpow_natCast,zpow_natCast,mul_pow,mul_pow,inv_pow,mul_add,pow_add,
    pow_mul,pow_mul,div_eq_mul_inv]
  ring

theorem measure_eq_on_compact {K : Set ℂ} [CompactSpace K] {μ ν : Measure K}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ p : ℕ, ∀ k : ℤ, ∫ z : K, harmonic (2*p) k z ∂μ =
      ∫ z : K, harmonic (2*p) k z ∂ν) : μ = ν := by
  let X : K →ᵇ ℂ := mkOfCompact ⟨fun z => radial z,by unfold radial; fun_prop⟩
  apply measure_eq_of_monomials (X := X) (fun _ _ e => Subtype.ext (radial_inj e))
  intro p q
  change (∫ z : K, radial z ^ p * star (radial z) ^ q ∂μ) =
    ∫ z : K, radial z ^ p * star (radial z) ^ q ∂ν
  simp only [radial_monomial]
  exact h _ _

#print axioms measure_eq_on_compact
end KiwiLean.S0005
