module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerRationalValuation

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open scoped BigOperators
variable {R P K : Type*} [CommRing R] [AddCommGroup P] [Module R P] [Field K]
variable {η : R →ₗ[R] P} {φ : R →+* K}

def evalWitnessZero : EvalWitness η φ (0:P) :=
  ⟨1,0,by simp,by simp⟩

theorem evalWitnessZero_value : (evalWitnessZero (η:=η) (φ:=φ)).value=0 := by
  simp [evalWitnessZero,EvalWitness.value]

def evalWitnessScale {p : P} (W : EvalWitness η φ p) (a : R) :
    EvalWitness η φ (a • p) :=
  ⟨W.den,a*W.num,W.regular,by rw [smul_comm,W.certificate,←map_smul]; rfl⟩

theorem evalWitnessScale_value {p : P} (W : EvalWitness η φ p) (a : R) :
    (evalWitnessScale W a).value=φ a * W.value := by
  simp [evalWitnessScale,EvalWitness.value,mul_div_assoc]

theorem evalWitness_finset_exists {I : Type*} (s : Finset I) (f : I→P) (a : I→R)
    (w : ∀ i,EvalWitness η φ (f i)) :
    ∃ W : EvalWitness η φ (∑ i∈s,a i • f i), W.value=∑ i∈s,φ (a i)*(w i).value := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨evalWitnessZero.congr (by simp),by simp [EvalWitness.value_congr,evalWitnessZero_value]⟩
  | insert j s hj ih =>
    obtain ⟨W,hW⟩ := ih
    refine ⟨((evalWitnessScale (w j) (a j)).add W).congr (by simp [hj]),?_⟩
    simp [hj,EvalWitness.value_congr,EvalWitness.value_add,evalWitnessScale_value,hW]

theorem evalWitness_finite_relation {I : Type*} [Fintype I] {p : P} (f : I→P) (a : I→R)
    (w : ∀ i,EvalWitness η φ (f i)) (W : EvalWitness η φ p)
    (hη : Function.Injective η) (eq : p=∑ i,a i • f i) :
    W.value=∑ i,φ (a i)*(w i).value := by
  obtain ⟨Z,hZ⟩ := evalWitness_finset_exists Finset.univ f a w
  rw [←hZ,EvalWitness.value_unique hη W (Z.congr eq.symm),EvalWitness.value_congr]

#print axioms evalWitness_finite_relation
end KiwiLean.Speyer.Structure.Penultimate
