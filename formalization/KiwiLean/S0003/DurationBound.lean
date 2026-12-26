import KiwiLean.S0003.GreenScale
import KiwiLean.S0003.SpectralRate

/-! Scale comparison for the principal rate and its time integral.
Here κ is the capacity of the unit ball, and M is total group capacity. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Real Rayleigh Filter
open scoped Topology

lemma duration_error {β : ℕ} {V value M U r κ u δ : ℝ} (vp : 0 < V)
    (mp : 0 < M) (rp : 0 < r) (kp : 0 < κ) (up : 0 < u)
    (ratio : |V * value / M - 1| ≤ δ) (small : δ ≤ 1) (size : M ≤ U*r^β) :
    value ≤ 2 * U * r^β / V ∧
    |value * (V*u/(κ*r^β)) - M * u / (κ*r^β)| ≤ (U / κ) * (u * δ) := by
  constructor
  · have H : V * value / M ≤ 2 := by linarith [(abs_le.mp ratio).2]
    rw [div_le_iff₀ mp] at H
    rw [le_div_iff₀ vp]
    linarith
  have B : M * u / (κ*r^β) ≤ U / κ * u := by
    rw [div_le_iff₀ (by positivity : 0 < κ*r^β)]
    apply (mul_le_mul_of_nonneg_right size up.le).trans
    exact le_of_eq (by field_simp)
  have E : value * (V*u/(κ*r^β)) - M * u / (κ*r^β) =
      (V * value / M - 1) * (M * u / (κ*r^β)) := by
    field_simp
  rw [E,abs_mul,abs_of_pos (by positivity : 0 < M*u/(κ*r^β))]
  exact (mul_le_mul ratio B (by positivity) ((abs_nonneg _).trans ratio)).trans
    (le_of_eq (by ring))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Form F} {K : Submodule ℝ F} (e : Equilibrium Q K)
    {ι : Type*} [Fintype ι] [Nonempty ι] {Ω : ι → Type*} {C : ι → ℝ}
    {G : (∀ i, Ω i) → ι → ι → ℝ}
    (cap : 0 < capacity Q K)
    (test : ∀ s w, mix s (G w) ∈ energyBounds e.trace)
    (recover : ∀ b ∈ energyBounds e.trace, ∃ s w, mix s (G w) ≤ b)

include cap test recover in
theorem duration_bound {β : ℕ} {r H U J u κ : ℝ} (rp : 0 < r)
    (dp : 0 < outerRadius J r) (hp : 0 ≤ H) (kp : 0 < κ) (up : 0 < u)
    (comp : Comparison Ω C G (H*outerRadius J r) (H/outerRadius J r^β))
    (size : (∑ i, C i) ≤ U*r^β)
    (localBound : H*outerRadius J r + H*U*(r/outerRadius J r)^β ≤ 1/2)
    (small : deviation β J (2*H) (2*H*U) (U/(Q.V*Q.g)) r ≤ 1) :
    bottom Q K ≤ 2 * U * r^β / Q.V ∧
    |bottom Q K * (Q.V*u/(κ*r^β)) - (∑ i, C i) * u / (κ*r^β)| ≤
      (U / κ) * (u * deviation β J (2*H) (2*H*U) (U/(Q.V*Q.g)) r) := by
  have pos : 0 < ∑ i, C i :=
    Finset.sum_pos (fun i _ => comp.positive i) Finset.univ_nonempty
  exact duration_error Q.vol pos rp kp up
    (scale_error e cap test recover dp hp comp size localBound) small size

end KiwiLean.S0003.Green
