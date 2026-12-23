import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic

/-! A group action on an irreducible complex representation spans every endomorphism.
Matrix-coefficient functions therefore separate tensors without assuming any branching rule. -/
namespace KiwiLean.S0047
noncomputable section
open scoped MonoidAlgebra TensorProduct
variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]

/-- Burnside density for the actual algebra representation, from Jacobson density and Schur. -/
theorem action_algebra_surjective (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ] :
    Function.Surjective ρ.asAlgebraHom := by
  classical
  let W := ρ.asModule
  let e := ρ.asModuleEquiv
  intro T
  let T' : Module.End ℂ W := e.symm.toLinearMap.comp (T.comp e.toLinearMap)
  let U : Module.End (Module.End ℂ[G] W) W := {
    toFun := T'
    map_add' := T'.map_add
    map_smul' := by
      intro A x
      obtain ⟨c,rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed ℂ
        (A := ℂ[G]) (V := W)).surjective A
      exact T'.map_smul c x }
  let b := Module.finBasis ℂ V
  obtain ⟨r,hr⟩ := jacobson_density U (Finset.univ.image fun i => e.symm (b i))
  refine ⟨r,b.ext fun i => ?_⟩
  have H := hr (e.symm (b i)) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)
  have he := congrArg e H
  change e (e.symm (T (e (e.symm (b i))))) = e (r • (e.symm (b i))) at he
  rw [e.apply_symm_apply,e.apply_symm_apply,Representation.asModuleEquiv_map_smul] at he
  simpa only [e,e.apply_symm_apply] using he.symm

def tensorPair (B : V ≃ₗ[ℂ] Module.Dual ℂ V) (A : Module.End ℂ V) :
    Module.Dual ℂ (V ⊗[ℂ] V) := TensorProduct.lift (B.toLinearMap.compl₂ A)

omit [Module.Finite ℂ V] in
@[simp] lemma tensorPair_tmul (B : V ≃ₗ[ℂ] Module.Dual ℂ V) (A : Module.End ℂ V) (x y : V) :
    tensorPair B A (x ⊗ₜ[ℂ] y) = B x (A y) := rfl

omit [Module.Finite ℂ V] in
private lemma pair_of_functional (B : V ≃ₗ[ℂ] Module.Dual ℂ V) (hB : ∀ x y, B x y = B y x)
    (F : Module.Dual ℂ (V ⊗[ℂ] V)) : ∃ T : Module.End ℂ V, tensorPair B T = F := by
  let T := B.symm.toLinearMap.comp (TensorProduct.curry F).flip
  refine ⟨T, TensorProduct.ext' fun x y => ?_⟩
  rw [tensorPair_tmul,hB]
  change B (B.symm _) x = _
  rw [B.apply_symm_apply]
  rfl

/-- All matrix coefficients against a group separate the full tensor square. -/
theorem matrix_coeff_separates (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ]
    (B : V ≃ₗ[ℂ] Module.Dual ℂ V) (hB : ∀ x y, B x y = B y x) (z : V ⊗[ℂ] V)
    (hz : ∀ g, tensorPair B (ρ g) z = 0) : z = 0 := by
  classical
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro F
  obtain ⟨T,rfl⟩ := pair_of_functional B hB F
  obtain ⟨r,rfl⟩ := action_algebra_surjective ρ T
  induction r using MonoidAlgebra.induction_linear with
  | zero =>
    have H : tensorPair B (ρ.asAlgebraHom 0) = 0 := TensorProduct.ext' fun x y => by simp
    rw [H]; rfl
  | single g c =>
    have H : tensorPair B (ρ.asAlgebraHom (MonoidAlgebra.single g c)) = c • tensorPair B (ρ g) :=
      TensorProduct.ext' fun x y => by simp [Representation.asAlgebraHom_single]
    rw [H,LinearMap.smul_apply,hz g,smul_zero]
  | add r s ih jh =>
    have H : tensorPair B (ρ.asAlgebraHom (r+s)) = tensorPair B (ρ.asAlgebraHom r) + tensorPair B (ρ.asAlgebraHom s) :=
      TensorProduct.ext' fun x y => by simp
    rw [H,LinearMap.add_apply,ih,jh,add_zero]

#print axioms matrix_coeff_separates
end
end KiwiLean.S0047
