module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerRationalValuation
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.RingHom

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped MonoidAlgebra
variable {G : Type*} [CommGroup G]

def shiftLin (g : G) : Module.End ℚ (G → ℚ) where
  toFun f x := f (g⁻¹*x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def shiftMonoid : G →* Module.End ℚ (G → ℚ) where
  toFun := shiftLin
  map_one' := by ext f x; simp [shiftLin]
  map_mul' := by
    intro g h
    ext f x
    change f ((g*h)⁻¹*x) = f (h⁻¹*(g⁻¹*x))
    rw [mul_inv_rev,mul_assoc]

noncomputable def shiftAlgebra : ℚ[G] →ₐ[ℚ] Module.End ℚ (G → ℚ) :=
  MonoidAlgebra.lift ℚ _ G shiftMonoid

noncomputable scoped instance : Module ℚ[G] (G → ℚ) :=
  Module.compHom _ (shiftAlgebra (G:=G)).toRingHom

noncomputable def deltaOne (x : G) : ℚ :=
  @ite ℚ (x=1) (Classical.propDecidable _) 1 0

noncomputable def etaLattice : ℚ[G] →ₗ[ℚ[G]] (G → ℚ) :=
  LinearMap.smulRight LinearMap.id deltaOne

theorem single_smul_apply (g x : G) (a : ℚ) (f : G → ℚ) :
    (MonoidAlgebra.single g a • f) x = a*f (g⁻¹*x) := by
  change (shiftAlgebra (MonoidAlgebra.single g a) f) x = _
  rw [shiftAlgebra,MonoidAlgebra.lift_single]
  rfl

theorem etaLattice_apply (u : ℚ[G]) (x : G) : etaLattice u x = u.coeff x := by
  induction u using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v w hv hw => simp [hv,hw]
  | single g a =>
    change (MonoidAlgebra.single g a • deltaOne) x = _
    rw [single_smul_apply]
    classical
    by_cases h : g=x
    · subst x
      simp [deltaOne]
    · have h' : g⁻¹*x ≠ 1 := fun hh => h (inv_mul_eq_one.mp hh)
      simp [deltaOne,h',Ne.symm h]

theorem etaLattice_injective : Function.Injective (etaLattice (G:=G)) := by
  intro u v h
  ext x
  simpa only [etaLattice_apply] using congrFun h x

noncomputable def characterG (g : G) : ℚ[G] := MonoidAlgebra.single g 1

noncomputable def rootDifference (g : G) : ℚ[G] := 1-characterG g

theorem rootDifference_apply (g : G) (f : G → ℚ) (x : G) :
    (rootDifference g • f) x = f x - f (g⁻¹*x) := by
  rw [rootDifference,sub_smul,one_smul,Pi.sub_apply,characterG,single_smul_apply,one_mul]

#print axioms etaLattice_injective
#print axioms rootDifference_apply

variable {K : Type*} [Field K]

noncomputable def periodicEval (φ : ℚ[G] →+* K) (f : G → ℚ) (g : G)
    (hp : ∀ x, f x = f (g⁻¹*x)) (h : φ (rootDifference g) ≠ 0) :
    EvalWitness etaLattice φ f where
  den := rootDifference g
  num := 0
  regular := h
  certificate := by
    funext x
    rw [rootDifference_apply,hp x,sub_self,map_zero]
    rfl

theorem periodicEval_value (φ : ℚ[G] →+* K) (f : G → ℚ) (g : G)
    (hp : ∀ x, f x = f (g⁻¹*x)) (h : φ (rootDifference g) ≠ 0) :
    (periodicEval φ f g hp h).value = 0 := by
  simp [periodicEval,EvalWitness.value]

#print axioms periodicEval_value
end KiwiLean.Speyer.Structure
