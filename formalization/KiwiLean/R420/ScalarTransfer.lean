module

public import KiwiLean.R420.Derivatives
public import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-! # Degree-one detection survives any field extension

Take coordinates in a basis of the larger field. Each coordinate
functional commutes with multiplication by a polynomial defined over
the ground field, so it preserves membership in the extended ideal. -/
public section
noncomputable section
namespace KiwiLean.R420
open MvPolynomial Module
set_option autoImplicit false

variable {V F L : Type*} [Field F] [Field L] [Algebra F L]

namespace Scalar
@[expose] def part (a : L →ₗ[F] F) (p : MvPolynomial V L) : MvPolynomial V F :=
  AddMonoidAlgebra.map a.toAddMonoidHom p

theorem coeff_part (a : L →ₗ[F] F) (p : MvPolynomial V L) (i : V →₀ ℕ) :
    (part a p).coeff i = a (p.coeff i) := rfl

theorem part_mul (a : L →ₗ[F] F) (p : MvPolynomial V L) (q : MvPolynomial V F) :
    part a (p * MvPolynomial.map (algebraMap F L) q) = part a p * q := by
  classical
  ext i
  rw [coeff_part,coeff_mul,coeff_mul,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [coeff_map,coeff_part,mul_comm _ (algebraMap _ _ _),← Algebra.smul_def,
    map_smul,smul_eq_mul,mul_comm]

theorem part_mem (a : L →ₗ[F] F) {I : Ideal (MvPolynomial V F)} {x : MvPolynomial V L}
    (hx : x ∈ Ideal.map (MvPolynomial.map (algebraMap F L)) I) : part a x ∈ I := by
  suffices h : ∀ b, part a (b*x) ∈ I by simpa using h 1
  unfold Ideal.map Ideal.span at hx
  induction hx using Submodule.span_induction with
  | zero =>
    intro b
    rw [mul_zero,show part a (0 : MvPolynomial V L) = 0 by ext; simp [coeff_part]]
    exact I.zero_mem
  | mem p hp =>
    obtain ⟨q,hq,rfl⟩ := hp
    intro b
    rw [part_mul]
    exact I.mul_mem_left _ hq
  | add x y _ _ u v =>
    intro b
    rw [mul_add,show part a (b*x + b*y) = part a (b*x) + part a (b*y) by
      ext; simp [coeff_part]]
    exact I.add_mem (u b) (v b)
  | smul c x _ u =>
    intro b
    rw [smul_eq_mul,← mul_assoc]
    exact u _

theorem rebuild {I : Ideal (MvPolynomial V F)} {x : MvPolynomial V L}
    (h : ∀ a : L →ₗ[F] F, part a x ∈ I) :
    x ∈ Ideal.map (MvPolynomial.map (algebraMap F L)) I := by
  classical
  let b := Module.Free.chooseBasis F L
  let S := x.support.biUnion (fun m => (b.repr (x.coeff m)).support)
  let T (i : Module.Free.ChooseBasisIndex F L) := MvPolynomial.map (algebraMap F L)
    (part (b.coord i) x)
  have e : x = ∑ i ∈ S, b i • T i := by
    ext m
    rw [coeff_sum]
    simp only [T,coeff_smul,coeff_map,coeff_part,smul_eq_mul]
    have sub : (b.repr (x.coeff m)).support ⊆ S := by
      by_cases hm : m ∈ x.support
      · exact Finset.subset_biUnion_of_mem (fun j => (b.repr (x.coeff j)).support) hm
      simp [notMem_support_iff.mp hm]
    rw [← Finset.sum_subset sub]
    · refine (b.linearCombination_repr (x.coeff m)).symm.trans ?_
      rw [Finsupp.linearCombination_apply,Finsupp.sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def,mul_comm]; rfl
    intro i _ hi
    have z : b.coord i (x.coeff m) = 0 := Finsupp.notMem_support_iff.mp hi
    rw [z,map_zero,mul_zero]
  rw [e]
  apply Ideal.sum_mem
  intro i _
  exact Submodule.smul_of_tower_mem _ (b i) (Ideal.mem_map_of_mem _ (h (b.coord i)))

end Scalar

theorem Detects.extend {I : Ideal (MvPolynomial V F)} {m : ℕ} (h : Detects I m)
    (L : Type*) [Field L] [Algebra F L] :
    Detects (Ideal.map (MvPolynomial.map (algebraMap F L)) I) m := by
  intro x hx kill
  apply Scalar.rebuild
  intro a
  apply h
  · intro i hi
    apply hx
    intro e
    exact hi (by rw [Scalar.coeff_part,e,map_zero])
  intro y hy
  rw [← Scalar.part_mul]
  exact Scalar.part_mem _ (kill _ (hy.map _))

#print axioms Detects.extend
end KiwiLean.R420
