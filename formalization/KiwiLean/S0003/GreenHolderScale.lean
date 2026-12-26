import KiwiLean.S0003.GreenScale

/-! Independent near-diagonal and cross errors: Hölder defect never weakens the reciprocal cross estimate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
namespace Green
open Rayleigh

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Form F} {K : Submodule ℝ F} (e : Equilibrium Q K)
    {ι : Type*} [Fintype ι] {Ω : ι → Type*} {C : ι → ℝ}
    {G : (∀ i, Ω i) → ι → ι → ℝ}
    (cap : 0 < capacity Q K)
    (test : ∀ s w, mix s (G w) ∈ energyBounds e.trace)
    (recover : ∀ b ∈ energyBounds e.trace, ∃ s w, mix s (G w) ≤ b)

include cap test recover

variable [Nonempty ι]

theorem holder_scale_error {β : ℕ} {r D H U α : ℝ} (dp : 0 < D)
    (hp : 0 ≤ H)
    (comp : Comparison Ω C G (H*D^α) (H/D^β))
    (size : (∑ i, C i) ≤ U*r^β)
    (small : H*D^α + H*U*(r/D)^β ≤ 1/2) :
    |Q.V * bottom Q K / (∑ i, C i) - 1| ≤
      2*H*D^α + 2*H*U*(r/D)^β + (U/(Q.V*Q.g))*r^β := by
  have B : H/D^β*(∑ i, C i) ≤ H*U*(r/D)^β := by
    apply (mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ H/D^β)).trans
    rw [div_pow]
    exact le_of_eq (by ring)
  have hDa : 0 ≤ D^α := rpow_nonneg dp.le _
  have M := separated_spectrum Q K ⟨e.v,e.hit,e.mean⟩ comp (by positivity) (mul_nonneg hp hDa)
    (dual_identity e cap test recover) ((add_le_add le_rfl B).trans small)
  have J := div_le_div_of_nonneg_right size (mul_pos Q.vol Q.gap).le
  apply M.trans
  rw [show U/(Q.V*Q.g)*r^β = U*r^β/(Q.V*Q.g) by ring]
  linarith

#print axioms holder_scale_error
end Green
end KiwiLean.S0003
