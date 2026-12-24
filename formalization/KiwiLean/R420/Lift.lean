module

public import KiwiLean.R420.Quadrics

/-! # The unique fixed quadratic correction to a multiplication relation

At a chosen origin, take a decomposition Q = ℓ z + ∑ θᵢ sᵢ in the
degree-two face ring. For Q = xy and z representing x*y, the difference
between xy − ℓ z and the quadratic correction below is the desired
quadric on the space of invisible forms. -/

public section
noncomputable section
namespace KiwiLean.R420.Origin
open Set Filter Topology
set_option autoImplicit false

variable {ι V D : Type*} [Fintype ι]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup D] [Module ℝ D]
  (B : V →ₗ[ℝ] V →ₗ[ℝ] D) (p : ι → V) (l : V)

theorem unique_correction {L : Submodule ℝ V} (hp : ∀ i, p i ∈ L) (hl : l ∈ L)
    {Q : D} {o : ι → ℝ}
    (near : ∀ᶠ u in 𝓝 o, Cancels B p l u ∧
      ∃ z ∈ L, ∃ s, Q = B l z + angular B p l u s)
    (ψ : V →ₗ[ℝ] ℝ) (unit : ψ l = 1) (origin : ∀ i, ψ (p i) = o i)
    {z : V} (hz : z ∈ L) (rep : ∃ s, Q = B l z + angular B p l o s) :
    ∃! q : (V →ₗ[ℝ] ℝ) → ℝ, ∃ s : ι → V, (∀ i, s i ∈ L) ∧
      Q = B l z + angular B p l o s ∧
      ∀ φ, q φ = ∑ i, φ (p i - o i • l) * φ (s i) := by
  obtain ⟨s,e⟩ := rep
  refine ⟨fun φ => ∑ i, φ (p i - o i • l) * φ (s i),
    ⟨s,lift_coefficients B p l hp hl near hz e,e,fun _ => rfl⟩,?_⟩
  rintro q ⟨r,_,a,h⟩
  funext φ
  have b : angular B p l o (r - s) = 0 := by
    rw [angular_sub,sub_eq_zero]
    exact add_left_cancel (a.symm.trans e)
  have diff := restriction_injective B p l (near.mono fun _ k => k.1) ψ unit origin b φ
  rw [h]
  simpa only [Pi.sub_apply,map_sub,mul_sub,Finset.sum_sub_distrib,sub_eq_zero] using diff

#print axioms unique_correction
end KiwiLean.R420.Origin
