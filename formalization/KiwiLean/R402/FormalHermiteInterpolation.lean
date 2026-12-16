module

public import KiwiLean.R402.HermiteJetEvaluation
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

/-!
# R402 (7): Hermite interpolation over the actual formal coefficient ring

Distinct closed-fiber centers make moving root differences units in
K[[λ]]. This is precisely what the constructive Chinese remainder
argument needs; no field of formal fractions or choice of complex
analytic branches is used. The weights are unique and survive reduction
at λ=0. Factorials are units because the base field has characteristic
zero.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FormalHermiteInterpolation

open scoped BigOperators
open Polynomial
open HermiteJetEvaluation (JetIndex)

noncomputable section

variable {R : Type*} [CommRing R] {I : Type*}

def powerFactor (a : I → R) (m : I → ℕ) (i : I) : Polynomial R := (X - C (a i)) ^ m i

def localJet (a : I → R) (m : I → ℕ) (e : JetIndex m) : Polynomial R →ₗ[R] R :=
  (lcoeff R e.2.val).comp (taylor (a e.1))

def allJets (a : I → R) (m : I → ℕ) : Polynomial R →ₗ[R] (JetIndex m → R) :=
  LinearMap.pi (localJet a m)

theorem root_power_dvd_iff_taylor (a : R) (m : ℕ) (p : Polynomial R) :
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

theorem localJet_eq_zero_of_dvd {a : I → R} {m : I → ℕ} {p : Polynomial R}
    (e : JetIndex m) (dv : powerFactor a m e.1 ∣ p) : localJet a m e p = 0 :=
  (root_power_dvd_iff_taylor (a e.1) (m e.1) p).mp dv e.2 e.2.isLt

variable [Fintype I]

def product (a : I → R) (m : I → ℕ) : Polynomial R := ∏ i, powerFactor a m i

theorem product_monic (a : I → R) (m : I → ℕ) : (product a m).Monic :=
  monic_prod_of_monic _ _ (fun i _ => (monic_X_sub_C (a i)).pow (m i))

theorem product_natDegree [Nontrivial R] (a : I → R) (m : I → ℕ) :
    (product a m).natDegree = ∑ i, m i := by
  unfold product
  rw [natDegree_prod_of_monic Finset.univ (powerFactor a m)
    (fun i _ => (monic_X_sub_C (a i)).pow (m i))]
  simp only [powerFactor, (monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one]

omit [Fintype I] in
theorem factors_coprime (a : I → R) (m : I → ℕ)
    (unitDiff : ∀ i j, i ≠ j → IsUnit (a i - a j)) :
    Pairwise (fun i j => IsCoprime (powerFactor a m i) (powerFactor a m j)) :=
  fun i j ne => (isCoprime_X_sub_C_of_isUnit_sub (unitDiff i j ne)).pow

/-- Explicit residue selectors: the i-th is one at its own powered
root ideal and zero in every other powered root ideal. -/
theorem residue_selectors (a : I → R) (m : I → ℕ)
    (unitDiff : ∀ i j, i ≠ j → IsUnit (a i - a j)) :
    ∃ E : I → Polynomial R,
      (∀ i, powerFactor a m i ∣ E i - 1) ∧
      (∀ i j, i ≠ j → powerFactor a m j ∣ E i) := by
  classical
  let complement (i : I) := ∏ j ∈ Finset.univ.erase i, powerFactor a m j
  have coprime (i : I) : IsCoprime (powerFactor a m i) (complement i) :=
    IsCoprime.prod_right fun j hj =>
      factors_coprime a m unitDiff (Finset.ne_of_mem_erase hj).symm
  choose u v bezout using coprime
  let E : I → Polynomial R := fun i => v i * complement i
  refine ⟨E,?_,?_⟩
  · intro i
    refine ⟨-u i, ?_⟩
    calc
      E i - 1 = (v i * complement i) - (u i * powerFactor a m i + v i * complement i) := by
        rw [bezout i]
      _ = powerFactor a m i * -u i := by ring
  · intro i j ne
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (powerFactor a m)
      (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ j⟩)) _

/-- Every prescribed Taylor coordinate is reached over the coefficient
ring itself, with zero-dimensional and empty-index cases included. -/
theorem allJets_surjective (a : I → R) (m : I → ℕ)
    (unitDiff : ∀ i j, i ≠ j → IsUnit (a i - a j)) : Function.Surjective (allJets a m) := by
  classical
  obtain ⟨E,diag,other⟩ := residue_selectors a m unitDiff
  intro v
  let P (i : I) := (taylorEquiv (a i)).symm (∑ j : Fin (m i), monomial j.val (v ⟨i,j⟩))
  refine ⟨∑ i, E i * P i, ?_⟩
  funext e
  change localJet a m e (∑ i, E i * P i) = v e
  rw [map_sum, Finset.sum_eq_single e.1]
  · have dv : powerFactor a m e.1 ∣ E e.1 * P e.1 - P e.1 := by
      have split : E e.1 * P e.1 - P e.1 = (E e.1 - 1) * P e.1 := by ring
      rw [split]
      exact dvd_mul_of_dvd_left (diag e.1) _
    have equal := localJet_eq_zero_of_dvd e dv
    rw [map_sub, sub_eq_zero] at equal
    rw [equal]
    change ((taylorEquiv (a e.1)) (P e.1)).coeff e.2.val = v e
    dsimp only [P]
    rw [AlgEquiv.apply_symm_apply, finsetSum_coeff, Finset.sum_eq_single e.2]
    · exact coeff_monomial_same _ _
    · intro j _ ne
      exact coeff_monomial_of_ne _ (fun h => ne (Fin.ext h.symm))
    · simp
  · intro i _ ne
    exact localJet_eq_zero_of_dvd e (dvd_mul_of_dvd_left (other i e.1 ne) _)
  · simp

theorem allJets_eq_zero_iff (a : I → R) (m : I → ℕ)
    (unitDiff : ∀ i j, i ≠ j → IsUnit (a i - a j)) (p : Polynomial R) :
    allJets a m p = 0 ↔ product a m ∣ p := by
  constructor
  · intro zero
    apply Fintype.prod_dvd_of_coprime (factors_coprime a m unitDiff)
    intro i
    apply (root_power_dvd_iff_taylor (a i) (m i) p).mpr
    intro j hj
    exact congrFun zero ⟨i,⟨j,hj⟩⟩
  · intro dv
    funext e
    exact localJet_eq_zero_of_dvd e ((Finset.dvd_prod_of_mem (powerFactor a m) (Finset.mem_univ e.1)).trans dv)

/-- The actual functional on the quotient has a unique Taylor
weight at every retained coordinate. -/
theorem functional_has_unique_taylor_weights (a : I → R) (m : I → ℕ)
    (unitDiff : ∀ i j, i ≠ j → IsUnit (a i - a j))
    (F : Polynomial R →ₗ[R] R) (vanish : ∀ p, product a m ∣ p → F p = 0) :
    ∃! weights : JetIndex m → R, ∀ p, F p = ∑ e, weights e * (allJets a m p e) := by
  classical
  let J := allJets a m
  have surj := allJets_surjective a m unitDiff
  have ker : J.ker ≤ F.ker := by
    intro p hp
    exact LinearMap.mem_ker.mpr (vanish p ((allJets_eq_zero_iff a m unitDiff p).mp (LinearMap.mem_ker.mp hp)))
  let G := J.liftOfSurjective surj ⟨F,ker⟩
  let e := Pi.basisFun R (JetIndex m)
  refine ⟨fun j => G (e j),?_,?_⟩
  · intro p
    have expansion : (∑ i, J p i • e i) = J p := e.sum_equivFun (J p)
    have evaluates : G (J p) = F p := LinearMap.equivOfSurjective_apply _ _
    calc
      F p = G (J p) := evaluates.symm
      _ = G (∑ i, J p i • e i) := congrArg G expansion.symm
      _ = ∑ i, G (e i) * J p i := by
        rw [map_sum]
        exact Finset.sum_congr rfl (fun i _ => (G.map_smul (J p i) (e i)).trans (mul_comm _ _))
  · intro w exactW
    funext j
    obtain ⟨p,hp⟩ := surj (e j)
    have evaluates : G (J p) = F p := LinearMap.equivOfSurjective_apply _ _
    rw [← hp, evaluates, exactW, hp]
    rw [Finset.sum_eq_single j]
    · simp [e]
    · intro i _ ne
      simp [e, Pi.basisFun_apply, ne.symm]
    · simp

end

end KiwiLean.R402.FormalHermiteInterpolation
