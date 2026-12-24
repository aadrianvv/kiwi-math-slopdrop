module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.RingTheory.MvPolynomial.Basic

public section

/-! # The factorial differential pairing

Multiplication by a variable is adjoint to ordinary partial differentiation.
In characteristic zero, every functional on a fixed homogeneous component
is represented by a homogeneous polynomial of that degree.
-/
noncomputable section
namespace KiwiLean.R420
open MvPolynomial Module
set_option autoImplicit false

variable {V K : Type*} [Fintype V] [Field K]

@[expose] def weight (m : V →₀ ℕ) : ℕ := ∏ v, (m v).factorial

theorem weight_pos (m : V →₀ ℕ) : 0 < weight m :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => (Nat.factorial_pos _).ne')

theorem weight_step (m : V →₀ ℕ) (i : V) :
    weight (m + Finsupp.single i 1) = weight m * (m i + 1) := by
  classical
  unfold weight
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun v => (m v).factorial) (Finset.mem_univ i)]
  have eq : ∏ v ∈ Finset.univ.erase i, ((m + Finsupp.single i 1 : V →₀ ℕ) v).factorial =
      ∏ v ∈ Finset.univ.erase i, (m v).factorial := by
    refine Finset.prod_congr rfl fun v hv => ?_
    simp only [Finsupp.add_apply,Finsupp.single_eq_of_ne (Finset.mem_erase.mp hv).1,add_zero]
  rw [eq,Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorial_succ,mul_comm (m i + 1),mul_assoc]

@[expose] def pair : MvPolynomial V K →ₗ[K] MvPolynomial V K →ₗ[K] K :=
  (basisMonomials V K).constr K fun m => (weight m : K) • lcoeff K m

theorem pair_monomial (m : V →₀ ℕ) (p : MvPolynomial V K) :
    pair (monomial m 1) p = weight m * p.coeff m := by
  change pair (basisMonomials V K m) p = _
  rw [pair,Basis.constr_basis]
  rfl

theorem pair_symm (p q : MvPolynomial V K) : pair p q = pair q p := by
  classical
  have eq : (pair (V:=V) (K:=K)).flip = pair := by
    refine (basisMonomials V K).ext fun m => (basisMonomials V K).ext fun n => ?_
    simp only [LinearMap.flip_apply,coe_basisMonomials,pair_monomial,coeff_monomial]
    by_cases h : m = n
    · rw [h]
    simp [h,Ne.symm h]
  exact DFunLike.congr_fun (DFunLike.congr_fun eq q) p

theorem pair_pderiv (i : V) (q p : MvPolynomial V K) :
    pair q (pderiv i p) = pair (q * X i) p := by
  have eq : pair.flip (pderiv i p) = (pair.flip p).comp (LinearMap.mulRight K (X i)) := by
    refine (basisMonomials V K).ext fun m => ?_
    simp only [LinearMap.comp_apply,LinearMap.mulRight_apply,LinearMap.flip_apply,
      coe_basisMonomials,X,monomial_mul_monomial,one_mul,pair_monomial,coeff_pderiv,weight_step,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    rw [mul_comm (p.coeff _),mul_assoc]
  exact DFunLike.congr_fun eq q

variable [CharZero K]

theorem pair_repr (f : MvPolynomial V K →ₗ[K] K) (n : ℕ) :
    ∃ p : MvPolynomial V K, p.IsHomogeneous n ∧
      ∀ q, pair q p = f (homogeneousComponent n q) := by
  classical
  let S := (Finsupp.finite_of_degree_eq (σ:=V) n).toFinset
  let c (m : V →₀ ℕ) := f (monomial m 1) / (weight m : K)
  let p := ∑ m ∈ S, monomial m (c m)
  have mem (m : V →₀ ℕ) : m ∈ S ↔ m.degree = n := Set.Finite.mem_toFinset _
  refine ⟨p,IsHomogeneous.sum _ _ _ (fun m h => isHomogeneous_monomial _ ((mem m).mp h)),?_⟩
  suffices eq : pair.flip p = f.comp (homogeneousComponent n) from DFunLike.congr_fun eq
  refine (basisMonomials V K).ext fun m => ?_
  simp only [LinearMap.flip_apply,LinearMap.comp_apply,coe_basisMonomials,pair_monomial,
    homogeneousComponent_of_mem (isHomogeneous_monomial (d:=m) (1:K) rfl)]
  have e : p.coeff m = if m ∈ S then c m else 0 := by
    simp [p,coeff_monomial]
  have nz : (weight m : K) ≠ 0 := Nat.cast_ne_zero.mpr (weight_pos m).ne'
  simp only [e,mem]
  by_cases h : m.degree = n
  · simp [c,h,mul_div_cancel₀ _ nz]
  simp [h,Ne.symm h]

#print axioms pair_pderiv
#print axioms pair_repr
end KiwiLean.R420
