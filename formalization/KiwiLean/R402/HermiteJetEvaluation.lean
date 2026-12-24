module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# The finite-split Hermite evaluations in R402 (7)

At a labelled root, the first m Taylor coefficients vanish exactly
when the corresponding linear factor occurs at least m times.
Different labelled roots yield coprime powers, so the whole Hermite
map has kernel precisely the product principal ideal. Exact
dimension shows it maps onto the prescribed local coordinates.
A functional annihilating that ideal is therefore a linear
combination of the ordinary derivative evaluations (in characteristic
zero). No analytic root labeling is asserted.
-/

namespace KiwiLean.R402.HermiteJetEvaluation

open scoped BigOperators
open Polynomial Module

noncomputable section

variable {K : Type*} [Field K] {I : Type*} [Fintype I]

abbrev JetIndex (m : I → ℕ) := Σ i, Fin (m i)

def rootProduct (a : I → K) (m : I → ℕ) : Polynomial K :=
  ∏ i, (X - C (a i)) ^ m i

theorem rootProduct_monic (a : I → K) (m : I → ℕ) : (rootProduct a m).Monic :=
  monic_prod_of_monic _ _ (fun i _ => (monic_X_sub_C (a i)).pow (m i))

theorem rootProduct_natDegree (a : I → K) (m : I → ℕ) :
    (rootProduct a m).natDegree = ∑ i, m i := by
  unfold rootProduct
  rw [natDegree_prod_of_monic Finset.univ (fun i => (X-C (a i))^m i)
    (fun i _ => (monic_X_sub_C (a i)).pow (m i))]
  simp only [natDegree_pow,natDegree_X_sub_C,mul_one]

def jetVector (a : I → K) (m : I → ℕ) : Polynomial K →ₗ[K] (JetIndex m → K) :=
  LinearMap.pi (fun ij => (lcoeff K ij.2.val).comp (taylor (a ij.1)))

theorem root_power_dvd_iff_taylor (a : K) (m : ℕ) (p : Polynomial K) :
    (X-C a)^m ∣ p ↔ ∀ j<m, (taylor a p).coeff j = 0 := by
  let T := taylorEquiv a
  have shifted : T ((X-C a)^m) = X^m := by
    change taylor a ((X-C a)^m) = X^m
    rw [taylor_pow,map_sub,taylor_X,taylor_C,add_sub_cancel_right]
  rw [← X_pow_dvd_iff]
  change (X-C a)^m ∣ p ↔ X^m ∣ T p
  rw [← shifted]
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨T q,map_mul _ _ _⟩
  · rintro ⟨q,eq⟩
    refine ⟨T.symm q,T.injective ?_⟩
    rw [map_mul,AlgEquiv.apply_symm_apply]
    exact eq

theorem jetVector_ker (a : I → K) (m : I → ℕ) (distinct : Function.Injective a) :
    (jetVector a m).ker = (Ideal.span {rootProduct a m}).restrictScalars K := by
  ext p
  rw [LinearMap.mem_ker]
  change jetVector a m p = 0 ↔ p ∈ Ideal.span {rootProduct a m}
  rw [Ideal.mem_span_singleton]
  constructor
  · intro zero
    apply Fintype.prod_dvd_of_coprime
    · intro i j hij
      exact ((pairwise_coprime_X_sub_C distinct) hij).pow
    · intro i
      apply (root_power_dvd_iff_taylor (a i) (m i) p).mpr
      intro j hj
      exact congrFun zero ⟨i,⟨j,hj⟩⟩
  · intro productDvd
    funext ij
    have localDvd : (X-C (a ij.1))^m ij.1 ∣ p :=
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ ij.1)).trans productDvd
    exact (root_power_dvd_iff_taylor (a ij.1) (m ij.1) p).mp localDvd ij.2 ij.2.isLt

theorem jetVector_surjective (a : I → K) (m : I → ℕ) (distinct : Function.Injective a) :
    Function.Surjective (jetVector a m) := by
  classical
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have dim := (jetVector a m).quotKerEquivRange.finrank_eq
  rw [jetVector_ker a m distinct] at dim
  have quotientDim : finrank K (Polynomial K ⧸ (Ideal.span {rootProduct a m}).restrictScalars K) =
      ∑ i, m i := by
    change finrank K (Polynomial K ⧸ Ideal.span {rootProduct a m}) = _
    rw [finrank_quotient_span_eq_natDegree,rootProduct_natDegree]
  rw [← dim,quotientDim,Module.finrank_pi,Fintype.card_sigma]
  simp only [Fintype.card_fin]

/-- All the indicated local coordinates are attained, and they are
unique on the quotient by the prescribed root product. -/
def jetQuotientEquiv (a : I → K) (m : I → ℕ) (distinct : Function.Injective a) :
    (Polynomial K ⧸ (Ideal.span {rootProduct a m}).restrictScalars K) ≃ₗ[K] (JetIndex m → K) :=
  (Submodule.quotEquivOfEq _ _ (jetVector_ker a m distinct).symm).trans
    ((jetVector a m).quotKerEquivOfSurjective (jetVector_surjective a m distinct))

theorem jetQuotientEquiv_mk (a : I → K) (m : I → ℕ) (distinct : Function.Injective a) (p : Polynomial K) :
    jetQuotientEquiv a m distinct (Submodule.Quotient.mk p) = jetVector a m p := by
  rw [jetQuotientEquiv,LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ _

/-- A functional on the split divisor quotient is a sum of labelled
Taylor coefficients. This statement does not need characteristic zero. -/
theorem functional_eq_sum_taylor (a : I → K) (m : I → ℕ) (distinct : Function.Injective a)
    (F : Polynomial K →ₗ[K] K) (factors : ∀ p, rootProduct a m ∣ p → F p = 0) :
    ∃ weights : JetIndex m → K, ∀ p : Polynomial K,
      F p = ∑ ij, weights ij * (taylor (a ij.1) p).coeff ij.2 := by
  classical
  let J := jetVector a m
  have contains : J.ker ≤ F.ker := by
    intro p hp
    apply LinearMap.mem_ker.mpr
    apply factors p
    rw [jetVector_ker a m distinct] at hp
    exact Ideal.mem_span_singleton.mp hp
  let G := J.liftOfSurjective (jetVector_surjective a m distinct) ⟨F,contains⟩
  let e := Pi.basisFun K (JetIndex m)
  refine ⟨fun ij => G (e ij),?_⟩
  intro p
  have expansion : (∑ i, J p i • e i) = J p := e.sum_equivFun (J p)
  have evaluates : G (J p) = F p := LinearMap.equivOfSurjective_apply _ _
  rw [← evaluates,← expansion,map_sum]
  simp only [map_smul,smul_eq_mul]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem ordinary_derivative_eq_factorial_taylor (r : K) (p : Polynomial K) (j : ℕ) :
    ((derivative^[j]) p).eval r = (j.factorial : K) * (taylor r p).coeff j := by
  have poly := congrFun (factorial_smul_hasseDeriv (R:=K) j) p
  have val := congrArg (fun f : Polynomial K => f.eval r) poly
  change (j.factorial • (hasseDeriv j p)).eval r = ((derivative^[j]) p).eval r at val
  rw [eval_smul,← Nat.cast_smul_eq_nsmul K,smul_eq_mul] at val
  rw [taylor_coeff]
  exact val.symm

/-- The exact ordinary-derivative version of the Hermite expansion.
The factorial absorption is justified by characteristic zero. -/
theorem functional_eq_sum_derivatives [CharZero K] (a : I → K) (m : I → ℕ)
    (distinct : Function.Injective a)
    (F : Polynomial K →ₗ[K] K) (factors : ∀ p, rootProduct a m ∣ p → F p = 0) :
    ∃ weights : (i : I) → Fin (m i) → K, ∀ p : Polynomial K,
      F p = ∑ i, ∑ j : Fin (m i), weights i j * ((derivative^[j.val]) p).eval (a i) := by
  obtain ⟨c,eq⟩ := functional_eq_sum_taylor a m distinct F factors
  refine ⟨fun i j => c ⟨i,j⟩ / (j.val.factorial : K),?_⟩
  intro p
  rw [eq,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [ordinary_derivative_eq_factorial_taylor,← mul_assoc]
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

end

end KiwiLean.R402.HermiteJetEvaluation
