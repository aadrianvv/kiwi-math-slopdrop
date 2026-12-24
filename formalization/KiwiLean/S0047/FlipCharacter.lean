import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Subrepresentation
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.Tactic

/-! Character of the actual positive and negative eigensubrepresentations of the tensor flip.
The calculation works over any characteristic-zero field and is independent of symmetric-group
character algorithms. In particular it applies unchanged to genuine complex Specht modules. -/
namespace KiwiLean.S0047
open Module LinearMap
open scoped TensorProduct
noncomputable section

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]

/-- Boolean indexing: true is the symmetric and false the alternating eigenspace. -/
def flipSign (k : Type*) [Field k] (positive : Bool) : k := if positive then 1 else -1

/-- The diagonal group action on the literal eigenspace of the actual tensor flip. -/
def signedSquare (ρ : Representation k G V) (positive : Bool) : Subrepresentation (ρ.tprod ρ) where
  toSubmodule := Module.End.eigenspace (TensorProduct.comm k V V).toLinearMap (flipSign k positive)
  apply_mem_toSubmodule g x hx := by
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    change TensorProduct.comm k V V (TensorProduct.map (ρ g) (ρ g) x) =
      flipSign k positive • TensorProduct.map (ρ g) (ρ g) x
    rw [← TensorProduct.map_comm]
    change TensorProduct.map (ρ g) (ρ g) (((TensorProduct.comm k V V).toLinearMap) x) = _
    rw [hx, map_smul]

/-- The crossed trace: contraction of two matrix indices after swapping the two tensor factors. -/
theorem tensor_flip_trace [FiniteDimensional k V] (f h : V →ₗ[k] V) :
    trace k (V ⊗[k] V) ((TensorProduct.map f h).comp (TensorProduct.comm k V V).toLinearMap) =
    trace k V (f.comp h) := by
  classical
  let b := Module.finBasis k V
  calc
    _ = ∑ i, ∑ j, (b.repr (f (b j)) i) * (b.repr (h (b i)) j) := by
      rw [trace_eq_matrix_trace k (b.tensorProduct b), Matrix.trace, Fintype.sum_prod_type]
      simp [Matrix.diag, LinearMap.toMatrix_apply, mul_comm]
    _ = trace k V (f.comp h) := by
      rw [trace_eq_matrix_trace k b, LinearMap.toMatrix_comp b b b, Matrix.trace]
      simp [Matrix.diag, Matrix.mul_apply, LinearMap.toMatrix_apply]

private def flipProjector (positive : Bool) : (V ⊗[k] V) →ₗ[k] (V ⊗[k] V) :=
  (2:k)⁻¹ • (LinearMap.id + flipSign k positive • (TensorProduct.comm k V V).toLinearMap)

private theorem flipProjector_mem (ρ : Representation k G V) (positive : Bool) (x : V ⊗[k] V) :
    flipProjector positive x ∈ (signedSquare ρ positive).toSubmodule := by
  change _ ∈ Module.End.eigenspace _ _
  rw [Module.End.mem_eigenspace_iff]
  cases positive <;> simp [flipProjector, flipSign, add_comm]

private theorem flipProjector_fixed [CharZero k] (ρ : Representation k G V) (positive : Bool)
    (x : (signedSquare ρ positive).toSubmodule) : flipProjector positive x.val = x.val := by
  have hx : (TensorProduct.comm k V V).toLinearMap x.val = flipSign k positive • x.val :=
    (Module.End.mem_eigenspace_iff.mp x.property)
  simp only [flipProjector, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, hx,
    smul_smul]
  have e : flipSign k positive * flipSign k positive = 1 := by cases positive <;> simp [flipSign]
  rw [e, one_smul, ← two_smul k, smul_smul, inv_mul_cancel₀ (by norm_num : (2:k) ≠ 0), one_smul]

/-- The character formula for the actual ± flip eigensubrepresentations. -/
theorem signedSquare_character [CharZero k] [FiniteDimensional k V]
    (ρ : Representation k G V) (positive : Bool) (g : G) :
    (signedSquare ρ positive).toRepresentation.character g =
    (2:k)⁻¹ * ((ρ.character g)^2 + flipSign k positive * ρ.character (g^2)) := by
  let E := signedSquare ρ positive
  let i := E.toSubmodule.subtype
  let p := (flipProjector (k:=k) (V:=V) positive).codRestrict E.toSubmodule (flipProjector_mem ρ positive)
  let a := E.toRepresentation g
  let A := TensorProduct.map (ρ g) (ρ g)
  have small : (a.comp p).comp i = a := by
    ext x
    exact congrArg (TensorProduct.map (ρ g) (ρ g)) (flipProjector_fixed ρ positive x)
  have big : i.comp (a.comp p) = A.comp (flipProjector positive) := by rfl
  change trace k E.toSubmodule a = _
  rw [← small, trace_comp_comm', big]
  simp only [flipProjector, LinearMap.comp_smul, LinearMap.comp_add, LinearMap.comp_id, map_smul,
    map_add, smul_eq_mul, A, trace_tensorProduct', tensor_flip_trace]
  rw [Representation.character, Representation.character, map_pow, pow_two]
  rfl

/-- An irreducible target has multiplicity the rank of the equivariant Hom; this formula
also holds for an arbitrary target, without irreducibility. -/
theorem signedSquare_intertwining_rank {H W : Type*} [Group H] [Fintype H] [Invertible (Nat.card H : k)]
    [CharZero k] [FiniteDimensional k V] [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (ρ : Representation k H V) (τ : Representation k H W) (positive : Bool) :
    (finrank k (Representation.IntertwiningMap τ (signedSquare ρ positive).toRepresentation) : k) =
    (Nat.card H : k)⁻¹ * ∑ g : H, ((2:k)⁻¹ * ((ρ.character g)^2 + flipSign k positive *
      ρ.character (g^2))) * τ.character g⁻¹ := by
  rw [← Representation.card_inv_mul_sum_char_mul_char_eq_finrank]
  simp_rw [signedSquare_character]

#print axioms tensor_flip_trace
#print axioms signedSquare_character
#print axioms signedSquare_intertwining_rank
end
end KiwiLean.S0047
