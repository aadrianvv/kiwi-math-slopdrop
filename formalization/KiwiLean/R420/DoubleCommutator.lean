module

public import KiwiLean.P26a.PencilSemisimple
public import Mathlib.FieldTheory.Perfect

public section

/-! # Removing a double commutator over the coefficient field

For a semisimple endomorphism F, a bilinear form B whose commutator
with F is F-balanced must itself be F-balanced. Polynomial evaluation
expresses the commutator with p(F) in terms of p'(F), so separability
of the minimal polynomial suffices. No eigenvalue extension is needed.
-/
namespace KiwiLean.R420
open Polynomial Module
set_option autoImplicit false

variable {K E R : Type*} [Field K] [AddCommGroup E] [Module K E]
    [AddCommGroup R] [Module K R]
    (F : Module.End K E) (B S : E →ₗ[K] E →ₗ[K] R)
    (diff : ∀ a b, B (F a) b = B a (F b) + S a b)
    (balanced : ∀ a b, S (F a) b = S a (F b))

include diff balanced in
theorem evaluate_commutator (p : K[X]) (a b : E) :
    B (aeval F p a) b = B a (aeval F p b) + S a (aeval F (derivative p) b) := by
  induction p using Polynomial.induction_on generalizing a b with
  | C c =>
    rw [aeval_C,derivative_C,map_zero,LinearMap.zero_apply,map_zero,add_zero]
    change B (c • a) b = B a (c • b)
    rw [map_smul,LinearMap.smul_apply,map_smul]
  | add p q hp hq =>
    simp only [map_add,LinearMap.add_apply,hp,hq]
    abel
  | monomial n c ih =>
    rw [pow_succ,← mul_assoc]
    conv_lhs => rw [map_mul,aeval_X,End.mul_apply,ih,diff,balanced]
    conv_rhs => rw [mul_comm _ X,derivative_mul,derivative_X,one_mul,map_add,
      map_mul _ X _,map_mul _ X _,aeval_X,LinearMap.add_apply,End.mul_apply,End.mul_apply,map_add]
    abel

include diff balanced in
theorem commutator_zero [PerfectField K] [FiniteDimensional K E]
    (h : F.IsSemisimple) (a b : E) : B (F a) b = B a (F b) := by
  let p := minpoly K F
  have zero : aeval F p = 0 := minpoly.aeval _ _
  have s : IsCoprime p (derivative p) :=
    PerfectField.separable_iff_squarefree.mpr h.minpoly_squarefree
  obtain ⟨u,v,e⟩ := s
  have eq := congrArg (aeval F) e
  rw [map_add,map_mul,zero,mul_zero,zero_add,mul_comm v,map_mul,map_one] at eq
  have t := evaluate_commutator F B S diff balanced p a (aeval F v b)
  simp only [zero,LinearMap.zero_apply,map_zero,zero_add] at t
  rw [← End.mul_apply,eq,End.one_apply] at t
  rw [diff,← t,add_zero]

#print axioms commutator_zero
end KiwiLean.R420
