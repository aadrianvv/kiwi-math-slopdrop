import KiwiLean.S0003.GreenHolderScale
import KiwiLean.S0003.GreenHolderRates

/-! Physical duration times the genuine principal spectral rate with a Hölder local parametrix; the separate reciprocal cross error is unchanged. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Green
open Real Rayleigh Filter
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q : Form F} {K : Submodule ℝ F} (e : Equilibrium Q K)
    {ι : Type*} [Fintype ι] [Nonempty ι] {Ω : ι → Type*} {C : ι → ℝ}
    {G : (∀ i, Ω i) → ι → ι → ℝ}
    (cap : 0 < capacity Q K)
    (test : ∀ s w, mix s (G w) ∈ energyBounds e.trace)
    (recover : ∀ b ∈ energyBounds e.trace, ∃ s w, mix s (G w) ≤ b)

include cap test recover in
theorem holder_duration_bound {β : ℕ} {r H U J u κ α : ℝ} (rp : 0 < r)
    (dp : 0 < outerRadius J r) (hp : 0 ≤ H) (kp : 0 < κ) (up : 0 < u)
    (comp : Comparison Ω C G (H*(outerRadius J r)^α) (H/outerRadius J r^β))
    (size : (∑ i, C i) ≤ U*r^β)
    (localBound : H*(outerRadius J r)^α + H*U*(r/outerRadius J r)^β ≤ 1/2)
    (small : holderDeviation β α J (2*H) (2*H*U) (U/(Q.V*Q.g)) r ≤ 1) :
    bottom Q K ≤ 2 * U * r^β / Q.V ∧
    |bottom Q K * (Q.V*u/(κ*r^β)) - (∑ i, C i) * u / (κ*r^β)| ≤
      (U / κ) * (u * holderDeviation β α J (2*H) (2*H*U) (U/(Q.V*Q.g)) r) := by
  have pos : 0 < ∑ i, C i :=
    Finset.sum_pos (fun i _ => comp.positive i) Finset.univ_nonempty
  have rel := holder_scale_error e cap test recover dp hp comp size localBound
  let μ : ℝ := ∑ i,C i
  have μp : 0<μ := pos
  let B:=holderDeviation β α J (2*H) (2*H*U) (U/(Q.V*Q.g)) r
  change |Q.V*bottom Q K/μ-1|≤B at rel
  change B≤1 at small
  have qm : Q.V*bottom Q K ≤ 2*μ := (div_le_iff₀ μp).mp (by linarith [(abs_le.mp rel).2])
  refine ⟨(le_div_iff₀ Q.vol).mpr (by change μ≤_ at size; nlinarith),?_⟩
  have den : 0<κ*r^β:=by positivity
  have F : μ*u/(κ*r^β) ≤ U*u/κ := by
    apply (div_le_div_iff₀ den kp).mpr
    change μ≤_ at size
    nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right size up.le) kp.le]
  have ident : bottom Q K*(Q.V*u/(κ*r^β))-μ*u/(κ*r^β)=(Q.V*bottom Q K/μ-1)*(μ*u/(κ*r^β)):=by
    field_simp
  change |bottom Q K*(Q.V*u/(κ*r^β))-μ*u/(κ*r^β)|≤ U/κ*(u*B)
  rw [ident,abs_mul,abs_of_pos (div_pos (mul_pos μp up) den)]
  exact (mul_le_mul rel F (by positivity) ((abs_nonneg _).trans rel)).trans (le_of_eq (by ring))

#print axioms holder_duration_bound
end KiwiLean.S0003.Green
