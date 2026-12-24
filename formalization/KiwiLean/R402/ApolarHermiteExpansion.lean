module

public import KiwiLean.R402.HermiteJetEvaluation
public import KiwiLean.R401.ApolarAlgebra
public import Mathlib.Algebra.Polynomial.Homogenize
public import Mathlib.Algebra.Polynomial.BigOperators

@[expose] public section

/-!
# Hermite expansion of an actual binary apolar functional

On the affine binary chart [t:1], dehomogenize the chosen homogeneous
equation. Assuming its roots and multiplicities are given, take the
monic root product and use ordinary polynomial division. The
homogeneous degree-k trace is unchanged on reducing modulo that
product, since the removed multiple belongs to the actual apolar
ideal. This transports the finite-split Hermite formula to the real
binary top functional; it does not assert how the roots move in a
family.
-/

namespace KiwiLean.R402.ApolarHermiteExpansion

open scoped BigOperators Polynomial
open Module
open R401.ApolarTrace R401.ApolarAlgebra
open R402.HermiteJetEvaluation

noncomputable section

variable {K : Type*} [Field K]

/-- Use the affine chart [t:1]. Interchanging the two binary coordinates
gives [1:t], the chart convention in the manuscript. -/
def dehom : MvPolynomial (Fin 2) K →ₐ[K] K[X] :=
  MvPolynomial.aeval ![Polynomial.X,1]

private theorem dehom_monomial (a : Fin 2 →₀ ℕ) (c : K) :
    dehom (MvPolynomial.monomial a c) = Polynomial.C c * Polynomial.X^(a 0) := by
  simp [dehom,MvPolynomial.aeval_monomial,Finsupp.prod_fintype,Fin.prod_univ_two]

theorem dehom_natDegree_le {k : ℕ} (f : H (Fin 2) K k) : (dehom f.val).natDegree ≤ k := by
  classical
  let p := f.val
  have homo : p ∈ MvPolynomial.homogeneousSubmodule (Fin 2) K k := f.property
  rw [MvPolynomial.homogeneousSubmodule_eq_finsupp_supported] at homo
  change (dehom p).natDegree ≤ k
  conv_lhs => arg 1; rw [p.as_sum]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro a ha
  rw [dehom_monomial]
  have mulDegree := Polynomial.natDegree_mul_le (p:=Polynomial.C (p.coeff a)) (q:=Polynomial.X ^ a 0)
  rw [Polynomial.natDegree_C,Polynomial.natDegree_X_pow,zero_add] at mulDegree
  have degree : a.degree = k := homo ha
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_two] at degree
  exact mulDegree.trans (by omega)

def homogeneousLift (k : ℕ) : K[X] →ₗ[K] H (Fin 2) K k :=
  (Polynomial.homogenizeLM k).codRestrict (H (Fin 2) K k)
    (fun p => Polynomial.isHomogeneous_homogenize p)

theorem dehom_homogeneousLift {k : ℕ} (p : K[X]) (within : p.natDegree≤k) :
    dehom (homogeneousLift k p).val = p :=
  Polynomial.aeval_homogenize_X_one p within

theorem homogeneousLift_dehom {k : ℕ} (f : H (Fin 2) K k) :
    homogeneousLift k (dehom f.val) = f :=
  Subtype.ext (Polynomial.homogenize_eq_of_isHomogeneous f.property rfl)

/-- A nonzero leading scalar does not matter for the apolar relation. -/
theorem monic_equation_mem_apolar {k b : ℕ} (top : H (Fin 2) K k →ₗ[K] K)
    (Q : H (Fin 2) K b) (inIdeal : Q.val ∈ apolarIdeal top)
    {p : K[X]} {c : K} (scalar : c≠0) (dehomEq : dehom Q.val = Polynomial.C c*p) :
    (homogeneousLift b p).val ∈ apolarIdeal top := by
  have eq : Q.val = MvPolynomial.C c * (homogeneousLift b p).val := by
    have h := congrArg Subtype.val (homogeneousLift_dehom Q)
    change (dehom Q.val).homogenize b = Q.val at h
    rw [dehomEq,Polynomial.homogenize_C_mul] at h
    exact h.symm
  have scaled := Ideal.mul_mem_left (apolarIdeal top) (MvPolynomial.C c⁻¹) inIdeal
  rw [eq,← mul_assoc,← map_mul,inv_mul_cancel₀ scalar,map_one,one_mul] at scaled
  exact scaled

/-- Extend the actual binary top trace to all univariate polynomials
by first reducing modulo the given monic apolar equation. -/
def remainderTrace {k : ℕ} (top : H (Fin 2) K k →ₗ[K] K) (p : K[X]) : K[X] →ₗ[K] K :=
  top.comp ((homogeneousLift k).comp (Polynomial.modByMonicHom p))

theorem remainderTrace_dvd_zero {k : ℕ} (top : H (Fin 2) K k →ₗ[K] K)
    {p : K[X]} (monic : p.Monic) {g : K[X]} (divides : p∣g) :
    remainderTrace top p g = 0 := by
  change top (homogeneousLift k (g %ₘ p)) = 0
  rw [(Polynomial.modByMonic_eq_zero_iff_dvd monic).mpr divides,map_zero,map_zero]

theorem remainderTrace_recovers {k b : ℕ} (top : H (Fin 2) K k →ₗ[K] K)
    {p : K[X]} (monic : p.Monic) (order : p.natDegree=b) (inside : b≤k)
    (inApolar : (homogeneousLift b p).val ∈ apolarIdeal top) (f : H (Fin 2) K k) :
    remainderTrace top p (dehom f.val) = top f := by
  let g := dehom f.val
  have divSmall : (g /ₘ p).natDegree ≤ k-b := by
    rw [Polynomial.natDegree_divByMonic _ monic,order]
    exact Nat.sub_le_sub_right (dehom_natDegree_le f) b
  have product : (p * (g /ₘ p)).homogenize k =
      p.homogenize b * (g /ₘ p).homogenize (k-b) := by
    conv_lhs => rw [show k=b+(k-b) by omega]
    exact Polynomial.homogenize_mul p (g /ₘ p) order.le divSmall
  have split := congrArg (fun h : K[X] => h.homogenize k) (Polynomial.modByMonic_add_div g p)
  change (g %ₘ p + p * (g /ₘ p)).homogenize k = g.homogenize k at split
  rw [Polynomial.homogenize_add,product] at split
  have traceSplit := congrArg (extendTop top) split
  have vanishes : extendTop top (p.homogenize b * (g /ₘ p).homogenize (k-b)) = 0 :=
    inApolar _
  have recovered : g.homogenize k = f.val := congrArg Subtype.val (homogeneousLift_dehom f)
  rw [map_add,vanishes,add_zero,recovered,extendTop_at_top top f] at traceSplit
  exact (extendTop_at_top top (homogeneousLift k (g %ₘ p))).symm.trans traceSplit

variable {I : Type*} [Fintype I]

/-- Exact finite-split version of R402 (7) for the actual homogeneous
binary top functional, with ordinary (not divided) derivatives. -/
theorem apolar_eq_sum_hermite [CharZero K] {k b : ℕ} (top : H (Fin 2) K k →ₗ[K] K)
    (inside : b≤k) (a : I → K) (m : I → ℕ) (distinct : Function.Injective a)
    (counts : (∑ i, m i) = b) (Q : H (Fin 2) K b)
    (Qrelation : Q.val ∈ apolarIdeal top) {c : K} (cNe : c≠0)
    (splits : dehom Q.val = Polynomial.C c * rootProduct a m) :
    ∃ weights : (i : I) → Fin (m i) → K, ∀ f : H (Fin 2) K k,
      top f = ∑ i, ∑ j : Fin (m i), weights i j *
        ((Polynomial.derivative^[j.val]) (dehom f.val)).eval (a i) := by
  let p := rootProduct a m
  have monic : p.Monic := rootProduct_monic a m
  have order : p.natDegree=b := (rootProduct_natDegree a m).trans counts
  have inIdeal : (homogeneousLift b p).val ∈ apolarIdeal top :=
    monic_equation_mem_apolar top Q Qrelation cNe splits
  obtain ⟨weights,express⟩ := functional_eq_sum_derivatives a m distinct (remainderTrace top p)
    (fun _ hd => remainderTrace_dvd_zero top monic hd)
  refine ⟨weights,?_⟩
  intro f
  exact (remainderTrace_recovers top monic order inside inIdeal f).symm.trans (express (dehom f.val))

end

end KiwiLean.R402.ApolarHermiteExpansion
