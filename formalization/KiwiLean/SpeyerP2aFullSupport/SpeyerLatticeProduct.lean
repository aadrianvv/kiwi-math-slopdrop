module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerLatticeEval
public import Mathlib.Algebra.MonoidAlgebra.MapDomain

@[expose] public section

namespace KiwiLean.Speyer.Structure
open scoped MonoidAlgebra
variable {G H K : Type*} [CommGroup G] [CommGroup H] [Field K]

noncomputable def latticeLeft : ℚ[G] →+* ℚ[G × H] :=
  MonoidAlgebra.mapDomainRingHom ℚ (MonoidHom.inl G H)

noncomputable def latticeRight : ℚ[H] →+* ℚ[G × H] :=
  MonoidAlgebra.mapDomainRingHom ℚ (MonoidHom.inr G H)

def crossLattice (f : G → ℚ) (g : H → ℚ) : G × H → ℚ :=
  fun x => f x.1 * g x.2

theorem latticeLeft_shift (d : ℚ[G]) (f : G → ℚ) (g : H → ℚ) :
    latticeLeft (H:=H) d • crossLattice f g = crossLattice (d • f) g := by
  induction d using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero,zero_smul,zero_smul]; ext x; simp [crossLattice]
  | add a b ha hb =>
    rw [map_add,add_smul,add_smul,ha,hb]
    ext x; simp [crossLattice,add_mul]
  | single a r =>
    change MonoidAlgebra.mapDomain (MonoidHom.inl G H) (MonoidAlgebra.single a r) • _ = _
    rw [MonoidAlgebra.mapDomain_single]
    ext x
    simp [single_smul_apply, crossLattice, MonoidHom.inl, mul_assoc]

theorem latticeRight_shift (d : ℚ[H]) (f : G → ℚ) (g : H → ℚ) :
    latticeRight (G:=G) d • crossLattice f g = crossLattice f (d • g) := by
  induction d using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero,zero_smul,zero_smul]; ext x; simp [crossLattice]
  | add a b ha hb =>
    rw [map_add,add_smul,add_smul,ha,hb]
    ext x; simp [crossLattice,mul_add]
  | single a r =>
    change MonoidAlgebra.mapDomain (MonoidHom.inr G H) (MonoidAlgebra.single a r) • _ = _
    rw [MonoidAlgebra.mapDomain_single]
    ext x
    simp [single_smul_apply, crossLattice, MonoidHom.inr]
    ring

theorem eta_cross (a : ℚ[G]) (b : ℚ[H]) :
    etaLattice (latticeLeft a*latticeRight b) = crossLattice (etaLattice a) (etaLattice b) := by
  have E : deltaOne (G:=G × H) = crossLattice (deltaOne (G:=G)) (deltaOne (G:=H)) := by
    funext x
    by_cases h₁ : x.1=1 <;> by_cases h₂ : x.2=1 <;> simp [deltaOne,crossLattice,Prod.ext_iff,h₁,h₂]
  change (latticeLeft (H:=H) a*latticeRight (G:=G) b) • deltaOne (G:=G × H) =
    crossLattice (a • deltaOne (G:=G)) (b • deltaOne (G:=H))
  rw [E,mul_smul,latticeRight_shift,latticeLeft_shift]

noncomputable def crossEval (φ : ℚ[G × H] →+* K) {f : G → ℚ} {g : H → ℚ}
    (A : EvalWitness etaLattice (φ.comp latticeLeft) f)
    (B : EvalWitness etaLattice (φ.comp latticeRight) g) :
    EvalWitness etaLattice φ (crossLattice f g) where
  den := latticeLeft A.den * latticeRight B.den
  num := latticeLeft A.num * latticeRight B.num
  regular := by rw [map_mul]; exact mul_ne_zero A.regular B.regular
  certificate := by
    rw [mul_smul,latticeRight_shift,latticeLeft_shift,A.certificate,B.certificate,eta_cross]

theorem crossEval_value (φ : ℚ[G × H] →+* K) {f : G → ℚ} {g : H → ℚ}
    (A : EvalWitness etaLattice (φ.comp latticeLeft) f)
    (B : EvalWitness etaLattice (φ.comp latticeRight) g) :
    (crossEval φ A B).value = A.value * B.value := by
  simp only [crossEval,EvalWitness.value,map_mul,RingHom.comp_apply,mul_div_mul_comm]

#print axioms crossEval_value
end KiwiLean.Speyer.Structure
