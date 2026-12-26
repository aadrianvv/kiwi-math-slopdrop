import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace KiwiLean.S0003
open ContinuousLinearMap Submodule Function
open scoped RealInnerProductSpace InnerProduct
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A compact variational resolvent constructed on the closure of the actual
form domain. The test subspace need only be dense in that closure, not in
all ambient L². -/
theorem killed_resolvent_injective (R : H→L[ℝ] H) (K : Submodule ℝ H) (B : H→H→ℝ)
    (hd : K.topologicalClosure=⊤) (hzero : ∀ v∈K,B 0 v=0)
    (hweak : ∀ x v, v∈K → ⟪R x,v⟫+B (R x) v=⟪x,v⟫) : Injective R := by
  change Function.Injective (R : H →ₗ[ℝ] H)
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro x hx
  have HR : R x=0 := hx
  have Hx : x∈Kᗮ := by
    rw [Submodule.mem_orthogonal']
    intro v hv
    have H := hweak x v hv
    rw [HR,inner_zero_left,hzero v hv,add_zero] at H
    exact H.symm
  have he : Kᗮ=⊥ := by rw [← K.orthogonal_closure,hd,Submodule.top_orthogonal_eq_bot]
  rwa [he] at Hx

theorem killed_resolvent_spectral_complete [CompleteSpace H] (R : H→L[ℝ] H) (hc : IsCompactOperator R)
    (hs : IsSelfAdjoint R) :
    (⨆ μ : ℝ, Module.End.eigenspace (R : H→ₗ[ℝ] H) μ)ᗮ=⊥ :=
  ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs.isSymmetric

theorem killed_resolvent_eigenvalue_bounds (R : H→L[ℝ] H) (hi : Injective R)
    (hn : ∀ x,0≤⟪x,R x⟫) (hc : ‖R‖≤1) {x : H} (hx : x≠0)
    {μ : ℝ} (he : R x=μ • x) : 0<μ ∧ μ≤1 := by
  have hn0 := hn x
  rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq] at hn0
  have hx2 : 0<‖x‖^2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
  have hμ : 0≤μ := nonneg_of_mul_nonneg_left hn0 hx2
  have hμ0 : μ≠0 := by
    intro H
    rw [H,zero_smul] at he
    exact hx (hi (he.trans R.map_zero.symm))
  have hp := lt_of_le_of_ne hμ (Ne.symm hμ0)
  have H := R.le_opNorm x
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hp] at H
  exact ⟨hp,le_trans ((mul_le_mul_iff_left₀ (norm_pos_iff.mpr hx)).mp H) hc⟩

/-- Positive eigenvalues correspond to genuine form-domain eigenvectors.
No differentiable heat law, Markov kernel, or Brownian path identity is
assumed or claimed by this variational spectral step. -/
theorem killed_resolvent_eigen_energy (R : H→L[ℝ] H) (K : Submodule ℝ H) (B : H→H→ℝ)
    (hr : ∀ x,R x∈K)
    (hsmul : ∀ x∈K, ∀ v∈K, ∀ c : ℝ, B (c • x) v=c*B x v)
    (hweak : ∀ x v, v∈K → ⟪R x,v⟫+B (R x) v=⟪x,v⟫)
    {x : H} {μ : ℝ} (hμ : μ≠0) (he : R x=μ • x) :
    x∈K ∧ ∀ v∈K, B x v=(μ⁻¹-1)*⟪x,v⟫ := by
  have hx : x∈K := by
    have H := K.smul_mem μ⁻¹ (hr x)
    rw [he,smul_smul,inv_mul_cancel₀ hμ,one_smul] at H
    exact H
  refine ⟨hx,fun v hv=>?_⟩
  have H := hweak x v hv
  rw [he,real_inner_smul_left,hsmul x hx v hv] at H
  calc
    B x v = (⟪x,v⟫-μ*⟪x,v⟫)/μ := (eq_div_iff hμ).mpr (by linarith)
    _ = _ := by field_simp [hμ]

#print axioms killed_resolvent_injective
#print axioms killed_resolvent_spectral_complete
#print axioms killed_resolvent_eigenvalue_bounds
#print axioms killed_resolvent_eigen_energy
end
end KiwiLean.S0003
