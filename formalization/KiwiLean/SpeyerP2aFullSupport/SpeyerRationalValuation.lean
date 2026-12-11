module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Tactic

@[expose] public section

namespace KiwiLean.Speyer.Structure

variable {R P K : Type*} [CommRing R] [AddCommGroup P] [Module R P] [Field K]

/-- A finite-difference certificate in a module of generating-function
    coefficients, evaluated wherever the displayed denominator is regular. -/
structure EvalWitness (η : R →ₗ[R] P) (φ : R →+* K) (f : P) where
  den : R
  num : R
  regular : φ den ≠ 0
  certificate : den • f = η num

variable {η : R →ₗ[R] P} {φ : R →+* K} {f g : P}

noncomputable def EvalWitness.value (A : EvalWitness η φ f) : K := φ A.num / φ A.den

def EvalWitness.congr (A : EvalWitness η φ f) (h : f = g) : EvalWitness η φ g := {
  den := A.den
  num := A.num
  regular := A.regular
  certificate := h ▸ A.certificate }

def EvalWitness.add (A : EvalWitness η φ f) (B : EvalWitness η φ g) : EvalWitness η φ (f+g) where
  den := A.den*B.den
  num := B.den*A.num+A.den*B.num
  regular := by rw [map_mul]; exact mul_ne_zero A.regular B.regular
  certificate := by
    rw [smul_add,mul_comm A.den B.den,mul_smul,A.certificate,
      mul_comm B.den A.den,mul_smul,B.certificate,map_add]
    simp only [← map_smul,smul_eq_mul]

def EvalWitness.neg (A : EvalWitness η φ f) : EvalWitness η φ (-f) where
  den := A.den
  num := -A.num
  regular := A.regular
  certificate := by rw [smul_neg,A.certificate,map_neg]

theorem EvalWitness.value_congr (A : EvalWitness η φ f) (h : f = g) :
    (A.congr h).value = A.value := rfl

theorem EvalWitness.value_add (A : EvalWitness η φ f) (B : EvalWitness η φ g) :
    (A.add B).value = A.value+B.value := by
  simp only [EvalWitness.value,EvalWitness.add,map_mul,map_add]
  field_simp [A.regular,B.regular]

theorem EvalWitness.value_neg (A : EvalWitness η φ f) :
    A.neg.value = -A.value := by simp [EvalWitness.value,EvalWitness.neg,neg_div]

theorem EvalWitness.value_unique (hη : Function.Injective η)
    (A B : EvalWitness η φ f) : A.value = B.value := by
  have H := congrArg (B.den • ·) A.certificate
  have H' := congrArg (A.den • ·) B.certificate
  rw [← mul_smul,mul_comm] at H
  rw [← mul_smul] at H'
  have he : B.den*A.num = A.den*B.num := by
    apply hη
    simp only [← smul_eq_mul,LinearMap.map_smul]
    exact H.symm.trans H'
  rw [EvalWitness.value,EvalWitness.value,div_eq_div_iff A.regular B.regular]
  have h := congrArg φ he
  simp only [map_mul] at h
  simpa only [mul_comm] using h

theorem evalW_cut_value (hη : Function.Injective η) {p a b e : P}
    (h : p = a+b-e) (P0 : EvalWitness η φ p)
    (A : EvalWitness η φ a) (B : EvalWitness η φ b) (E0 : EvalWitness η φ e) :
    P0.value = A.value+B.value-E0.value := by
  rw [EvalWitness.value_unique hη P0 ((A.add B).add E0.neg |>.congr
    (by simpa only [sub_eq_add_neg] using h.symm)),
    EvalWitness.value_congr,EvalWitness.value_add,EvalWitness.value_add,EvalWitness.value_neg,sub_eq_add_neg]

#print axioms evalW_cut_value
end KiwiLean.Speyer.Structure
