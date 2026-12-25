import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-! Diagonal positive coordinate changes on polynomial representatives. -/
noncomputable section
namespace KiwiLean.R420.Wall
open MvPolynomial
set_option autoImplicit false
variable {V : Type*}

def diagHom (c : V→ℝ) : MvPolynomial V ℝ →ₐ[ℝ] MvPolynomial V ℝ :=
  aeval (fun i => c i • X i)

theorem diag_X (c : V→ℝ) (i : V) :
    diagHom c (X i) = c i • X i := by simp [diagHom]

theorem diag_comp (c b : V→ℝ) :
    (diagHom c).comp (diagHom b) = diagHom (fun i => c i*b i) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,diag_X,map_smul,diag_X,smul_smul,mul_comm (b i),diag_X]

theorem diag_one : diagHom (fun _ : V => (1:ℝ)) = AlgHom.id ℝ _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp [diag_X]

def diagEquiv (c : V→ℝ) (nz : ∀ i,c i≠0) :
    MvPolynomial V ℝ ≃ₐ[ℝ] MvPolynomial V ℝ :=
  AlgEquiv.ofAlgHom (diagHom c) (diagHom (fun i => (c i)⁻¹))
    (by rw [diag_comp,show (fun i => c i*(c i)⁻¹)=(fun _=>1) by
      funext i; exact mul_inv_cancel₀ (nz i),diag_one])
    (by rw [diag_comp,show (fun i => (c i)⁻¹*c i)=(fun _=>1) by
      funext i; exact inv_mul_cancel₀ (nz i),diag_one])

theorem diag_mon (c : V→ℝ) (s : Finset V) :
    diagHom c (∏ i ∈ s, (X i : MvPolynomial V ℝ)) =
      (∏ i ∈ s,c i) • ∏ i ∈ s,X i := by
  rw [map_prod]
  simp_rw [diag_X]
  exact Finset.prod_smul s c X

theorem diag_form [Fintype V] (c b : V→ℝ) :
    diagHom c (∑ i,b i • (X i : MvPolynomial V ℝ)) =
      ∑ i,(b i*c i) • X i := by
  rw [map_sum]
  simp_rw [map_smul,diag_X,smul_smul]

theorem diag_homogeneous (c : V→ℝ) {j : ℕ} {p : MvPolynomial V ℝ}
    (h : p.IsHomogeneous j) :
    (diagHom c p).IsHomogeneous j := by
  unfold diagHom
  simpa only [one_mul] using h.aeval (fun i => c i • (X i : MvPolynomial V ℝ))
    (n:=1) (fun i => (mem_homogeneousSubmodule _ _).mp ((homogeneousSubmodule V ℝ 1).smul_mem (c i) ((mem_homogeneousSubmodule _ _).mpr (isHomogeneous_X ℝ i))))

#print axioms diagEquiv
#print axioms diag_homogeneous
end KiwiLean.R420.Wall
