import KiwiLean.S0003.Equilibrium

/-! Dual Green energy as the best upper bound on the variational
functional 2ν(f) − E(f) for mean-zero f. Describing the dual via
upper bounds allows competitors with infinite energy to be ignored.
No integral representation of the Green kernel is assumed here. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Rayleigh

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {Q : Form F} {K : Submodule ℝ F}

def energyBounds (T : Trace Q K) : Set ℝ :=
  {b | ∃ L : F →ₗ[ℝ] ℝ, L Q.one = 1 ∧ (∀ f, T.positive f → 0 ≤ L f) ∧
    (∀ f ∈ K, L f = 0) ∧ ∀ f, Q.mean f = 0 → 2 * L f - Q.energy f ≤ b}

namespace Equilibrium
variable (e : Equilibrium Q K)

lemma lower_energy (pos : 0 < capacity Q K) {b : ℝ} (hb : b ∈ energyBounds e.trace) :
    (capacity Q K)⁻¹ ≤ b := by
  obtain ⟨L,unit,_,target,B⟩ := hb
  have H := target _ e.hit
  rw [map_sub,unit,sub_eq_zero] at H
  have T := B ((capacity Q K)⁻¹ • e.v) (by rw [map_smul,e.mean,smul_zero])
  rw [map_smul,smul_eq_mul,← H,mul_one,Q.hom,e.minimal] at T
  exact le_trans (le_of_eq (by field_simp; ring)) T

lemma attains (pos : 0 < capacity Q K) : (capacity Q K)⁻¹ ∈ energyBounds e.trace := by
  refine ⟨(capacity Q K)⁻¹ • e.charge,?_,?_,?_,?_⟩
  · rw [LinearMap.smul_apply,smul_eq_mul,e.mass,inv_mul_cancel₀ pos.ne']
  · intro f hf
    exact mul_nonneg (inv_nonneg.mpr pos.le) (e.positive hf)
  · intro f hf
    rw [LinearMap.smul_apply,e.supported hf,smul_zero]
  intro f hf
  have B := Q.nn (e.v + (-capacity Q K) • f)
  rw [e.expand,e.minimal] at B
  rw [LinearMap.smul_apply,smul_eq_mul,e.charge_apply,hf,mul_zero,add_zero]
  field_simp
  apply le_of_mul_le_mul_left _ pos
  nlinarith

theorem dual_capacity (pos : 0 < capacity Q K) :
    sInf (energyBounds e.trace) = (capacity Q K)⁻¹ :=
  le_antisymm (csInf_le ⟨_,fun _ hb => e.lower_energy pos hb⟩ (e.attains pos))
    (le_csInf ⟨_,e.attains pos⟩ fun _ hb => e.lower_energy pos hb)

#print axioms dual_capacity
end Equilibrium
end KiwiLean.S0003.Rayleigh
