import KiwiLean.S0003.GreenSpectrum
import KiwiLean.S0003.DualCapacity

/-! Spectral rate at geometric scale. The representation assumptions
identify the energy of a mixture with an upper bound for the dual
functional and allow recovery of some mixture from each finite dual
bound. They do not require a prescribed optimal split. -/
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

lemma dual_identity : capacity Q K * minimumEnergy G = 1 := by
  obtain ⟨s,w,b⟩ := recover _ (e.attains cap)
  have L : (capacity Q K)⁻¹ ∈ lowerBounds (costs G) := by
    rintro _ ⟨s,w,rfl⟩
    exact e.lower_energy cap (test s w)
  have E : minimumEnergy G = (capacity Q K)⁻¹ :=
    le_antisymm ((csInf_le ⟨_,L⟩ ⟨s,w,rfl⟩).trans b)
      (le_csInf ⟨_,s,w,rfl⟩ L)
  rw [E,mul_inv_cancel₀ cap.ne']

variable [Nonempty ι]

theorem scale_error {β : ℕ} {r D H U : ℝ} (dp : 0 < D)
    (hp : 0 ≤ H)
    (comp : Comparison Ω C G (H*D) (H/D^β))
    (size : (∑ i, C i) ≤ U*r^β)
    (small : H*D + H*U*(r/D)^β ≤ 1/2) :
    |Q.V * bottom Q K / (∑ i, C i) - 1| ≤
      2*H*D + 2*H*U*(r/D)^β + (U/(Q.V*Q.g))*r^β := by
  have B : H/D^β*(∑ i, C i) ≤ H*U*(r/D)^β := by
    apply (mul_le_mul_of_nonneg_left size (by positivity : 0 ≤ H/D^β)).trans
    rw [div_pow]
    exact le_of_eq (by ring)
  have M := separated_spectrum Q K ⟨e.v,e.hit,e.mean⟩ comp (by positivity) (by positivity)
    (dual_identity e cap test recover) ((add_le_add le_rfl B).trans small)
  have J := div_le_div_of_nonneg_right size (mul_pos Q.vol Q.gap).le
  apply M.trans
  rw [show U/(Q.V*Q.g)*r^β = U*r^β/(Q.V*Q.g) by ring]
  linarith

end Green
end KiwiLean.S0003
