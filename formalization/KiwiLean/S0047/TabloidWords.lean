import OAI.RepresentationTheory.Saxl.Basic
import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! Mapping the rational tabloid permutation basis to the delta functions of its row words.
This is the actual equivariant rational-to-complex linear map, before restriction to the two
Specht models. -/
open OAI.Saxl
open scoped TensorProduct
namespace KiwiLean.S0047
noncomputable section

theorem wordRep_single {n d : ℕ} (g : Equiv.Perm (Fin n)) (v : Fin n → Fin d) :
    wordRep n d g (Pi.single v (1 : ℂ)) = Pi.single (v ∘ g.symm) (1 : ℂ) := by
  classical
  funext w
  have hh : w ∘ g = v ↔ w = v ∘ g.symm := by
    constructor
    · intro h
      funext i
      simpa [Function.comp] using congrFun h (g⁻¹ i)
    · rintro rfl
      funext i; simp
  change (Pi.single v (1 : ℂ) : WordSpace n d) (w ∘ g) =
    (Pi.single (v ∘ g.symm) (1 : ℂ) : WordSpace n d) w
  simp [Pi.single_apply, hh]

def tabloidWordLinear {n d : ℕ} {Q : Type*} (w : Q → Fin n → Fin d) :
    MonoidAlgebra ℚ Q →ₗ[ℚ] WordSpace n d :=
  (MonoidAlgebra.basis Q ℚ).constr ℚ (fun q => Pi.single (w q) (1 : ℂ))

@[simp] theorem tabloidWordLinear_single {n d : ℕ} {Q : Type*} (w : Q → Fin n → Fin d) (q : Q) :
    tabloidWordLinear w (MonoidAlgebra.single q 1) = Pi.single (w q) (1 : ℂ) := by
  rw [← MonoidAlgebra.basis_apply ℚ q]
  exact Module.Basis.constr_basis _ _ _ _

theorem tabloidWordLinear_equivariant {n d : ℕ} {Q : Type*} [MulAction (Equiv.Perm (Fin n)) Q]
    (w : Q → Fin n → Fin d) (hw : ∀ (g : Equiv.Perm (Fin n)) q, w (g • q) = w q ∘ g.symm)
    (g : Equiv.Perm (Fin n)) (x : MonoidAlgebra ℚ Q) :
    tabloidWordLinear w (Representation.ofMulAction ℚ (Equiv.Perm (Fin n)) Q g x) =
    wordRep n d g (tabloidWordLinear w x) := by
  have hl : (tabloidWordLinear w).comp (Representation.ofMulAction ℚ _ Q g) =
      ((wordRep n d g).restrictScalars ℚ).comp (tabloidWordLinear w) := by
    apply (MonoidAlgebra.basis Q ℚ).ext
    intro q
    simp only [MonoidAlgebra.basis_apply, LinearMap.comp_apply, Representation.ofMulAction_single,
      tabloidWordLinear_single, LinearMap.restrictScalars_apply, hw, wordRep_single]
  exact LinearMap.congr_fun hl x

/-- Extending an equivariant map into an actual complex representation by scalar extension
preserves equivariance, and its values on rational generators are unchanged. -/
def scalarExtendIntertwiner {G V W : Type*} [Monoid G] [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℂ W] [Module ℚ W] [IsScalarTower ℚ ℂ W]
    (ρ : Representation ℚ G V) (ρℂ : Representation ℂ G (ℂ ⊗[ℚ] V))
    (hρ : ∀ g, ρℂ g = (ρ g).baseChange ℂ)
    (σ : Representation ℂ G W) (f : V →ₗ[ℚ] W)
    (hf : ∀ g x, f (ρ g x) = σ g (f x)) :
    Representation.IntertwiningMap ρℂ σ where
  toLinearMap := f.liftBaseChange ℂ
  isIntertwining' g := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a v => simp [hρ, hf]
    | add z t hz ht => simpa only [LinearMap.comp_apply, map_add] using congrArg₂ (· + ·) hz ht

#print axioms tabloidWordLinear_equivariant
#print axioms scalarExtendIntertwiner
end
end KiwiLean.S0047
