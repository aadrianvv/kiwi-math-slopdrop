import KiwiLean.S0003.GreenPotentials

/-! Mixtures test the full target. Representing the positive
equilibrium charge suffices for the converse. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green.Potentials
open Rayleigh
open scoped RealInnerProductSpace

variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Q : Form F} {K : Submodule ℝ F}
    {ι : Type*} [Fintype ι] {Ω : ι → Type*}
    {G : (∀ i, Ω i) → ι → ι → ℝ} {D : F →ₗ[ℝ] H}

theorem test {T : Trace Q K} (P : Potentials T D G) (s : Split ι) (w : ∀ i, Ω i) :
    mix s (G w) ∈ energyBounds T := by
  refine ⟨P.law s w,?_,?_,?_,?_⟩
  · simp [law_apply,P.mass,s.sum]
  · intro f hf
    rw [law_apply]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (s.nn i) (P.positive i _ _ hf)
  · intro f hf
    rw [law_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [P.support _ _ _ hf,mul_zero]
  intro f hf
  have L := sq_nonneg ‖D (P.potential s w) - D f‖
  rw [norm_sub_sq_real,← P.gradient,← P.gradient,P.equation s w f hf,
    P.exact_energy] at L
  linarith

theorem recover (e : Equilibrium Q K) (P : Potentials e.trace D G) (pos : 0 < capacity Q K)
    (representation : ∃ s w, e.charge = capacity Q K • P.law s w)
    (b : ℝ) (hb : b ∈ energyBounds e.trace) : ∃ s w, mix s (G w) ≤ b := by
  obtain ⟨s,w,lawEq⟩ := representation
  refine ⟨s,w,le_trans ?_ (e.lower_energy pos hb)⟩
  have B := Q.nn (e.v + (-capacity Q K) • P.potential s w)
  have L := e.charge_apply (P.potential s w)
  rw [P.zero_mean,mul_zero,add_zero,lawEq,LinearMap.smul_apply,smul_eq_mul,P.identity] at L
  rw [e.expand,e.minimal,← L,P.exact_energy] at B
  rw [← one_div,le_div_iff₀ pos]
  apply le_of_mul_le_mul_left _ pos
  linarith

#print axioms test
#print axioms recover
end KiwiLean.S0003.Green.Potentials
