module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Connected.TotallyDisconnected
public import Mathlib.LinearAlgebra.BilinearForm.Basic

public section

/-! # Openness of positivity on a fixed subspace

Only pointwise continuity of the bilinear forms is required. In basis
coordinates the joint value on a point and a vector is continuous.
Compactness of the coordinate unit sphere makes positivity uniform.
-/
noncomputable section
namespace KiwiLean.R420.Signature
open Module Topology Filter
set_option autoImplicit false

variable {E X : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace X]

@[expose] def Positive (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (P : Submodule ℝ E) : Prop :=
  ∀ x ∈ P, x ≠ 0 → 0 < B x x

variable {B : X → E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {a : X}
    (c : ∀ x y, Continuous (fun t => B t x y))

include c

theorem joint {ι : Type*} [Fintype ι] (g : (ι → ℝ) →ₗ[ℝ] E) :
    Continuous (fun z : X × (ι → ℝ) => B z.1 (g z.2) (g z.2)) := by
  let b := Pi.basisFun ℝ ι
  have eq (z : X × (ι → ℝ)) :
      B z.1 (g z.2) (g z.2) =
        ∑ i, ∑ j, z.2 i * (z.2 j * B z.1 (g (b j)) (g (b i))) := by
    have e : g z.2 = ∑ i, z.2 i • g (b i) := by
      simpa only [map_sum,map_smul,Pi.basisFun_repr,b] using (congrArg g (b.sum_repr z.2)).symm
    rw [e]
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  simp_rw [eq]
  apply continuous_finsetSum
  intro i _
  apply continuous_finsetSum
  intro j _
  exact ((continuous_apply i).comp continuous_snd).mul
    (((continuous_apply j).comp continuous_snd).mul ((c _ _).comp continuous_fst))

theorem open_positive {P : Submodule ℝ E} [FiniteDimensional ℝ P] (h : Positive (B a) P) :
    ∀ᶠ t in 𝓝 a, Positive (B t) P := by
  let I := Fin (finrank ℝ P)
  let e : P ≃ₗ[ℝ] (I → ℝ) := (finBasis ℝ P).equivFun
  let g := P.subtype.comp e.symm.toLinearMap
  have pos : ∀ᶠ t in 𝓝 a, ∀ x ∈ Metric.sphere (0 : I → ℝ) 1, 0 < B t (g x) (g x) := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro x hx
    apply (isOpen_lt continuous_const (joint c g)).mem_nhds
    apply h _ (e.symm x).property
    intro zero
    have eq : e.symm x = 0 := Subtype.ext zero
    have xz : x = 0 := e.symm.injective (eq.trans (map_zero _).symm)
    simp [xz] at hx
  filter_upwards [pos] with t hp
  intro x hx nz
  let v : P := ⟨x,hx⟩
  let y := e v
  have ne : y ≠ 0 := fun hy => nz (congrArg Subtype.val
    (e.injective (hy.trans (map_zero e).symm)))
  have ge : 0 < ‖y‖ := norm_pos_iff.mpr ne
  have mem : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : I → ℝ) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ge.le),
      inv_mul_cancel₀ ge.ne']
  have lt := hp _ mem
  have eq : g y = x := congrArg Subtype.val (e.symm_apply_apply v)
  rw [map_smul,eq,map_smul (B t),LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc] at lt
  exact pos_of_mul_pos_right lt (mul_self_nonneg _)

#print axioms open_positive
end KiwiLean.R420.Signature
