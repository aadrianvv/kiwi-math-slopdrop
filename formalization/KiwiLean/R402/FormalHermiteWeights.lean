module

public import KiwiLean.R402.FormalHermiteInterpolation

@[expose] public section

/-!
# R402: the formal Hermite weights freeze at the actual closed trace

The formal roots and their coefficients vary with the direction.
Specializing the exact interpolation formula gives the formula for
the same closed-fiber trace. Uniqueness, rather than compatible
choices of Bézout witnesses, identifies every frozen coefficient.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FormalHermiteWeights

open scoped BigOperators
open Polynomial
open FormalHermiteInterpolation
open HermiteJetEvaluation (JetIndex)

noncomputable section

variable {K : Type*} [Field K] {I : Type*} [Fintype I]

abbrev S (K : Type*) := PowerSeries K

private theorem constantCoeff_C_leftInverse :
    Function.LeftInverse (PowerSeries.constantCoeff (R := K)) PowerSeries.C :=
  PowerSeries.constantCoeff_C

theorem constantCoeff_product (z : I → S K) (m : I → ℕ) :
    (product z m).map (PowerSeries.constantCoeff (R := K)) =
      product (fun i => (z i).constantCoeff) m := by
  change Polynomial.mapRingHom (PowerSeries.constantCoeff (R := K)) (∏ i, powerFactor z m i) = _
  rw [map_prod, product]
  apply Finset.prod_congr rfl
  intro i _
  change (((X - C (z i)) ^ m i).map (PowerSeries.constantCoeff (R := K))) =
    (X - C ((z i).constantCoeff)) ^ m i
  rw [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]

omit [Fintype I] in
/-- The same finite chart labels work over the power series ring
because each difference has a nonzero constant term. -/
theorem formal_unit_differences (t : I → K) (z : I → S K) (distinct : Function.Injective t)
    (centers : ∀ i, (z i).constantCoeff = t i) :
    ∀ i j, i ≠ j → IsUnit (z i - z j) := by
  intro i j ne
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  rw [map_sub,centers i,centers j]
  exact (sub_ne_zero.mpr (distinct.ne ne)).isUnit

omit [Fintype I] in
theorem allJets_constantCoeff (t : I → K) (z : I → S K) (m : I → ℕ)
    (centers : ∀ i, (z i).constantCoeff = t i) (p : Polynomial (S K)) (e : JetIndex m) :
    (allJets z m p e).constantCoeff =
      allJets t m (p.map (PowerSeries.constantCoeff (R := K))) e := by
  change PowerSeries.constantCoeff ((taylor (z e.1) p).coeff e.2.val) =
    (taylor (t e.1) (p.map (PowerSeries.constantCoeff (R := K)))).coeff e.2.val
  rw [← Polynomial.coeff_map, Polynomial.map_taylor, centers e.1]

/-- Taylor weight vectors over the base field are independent of
which direction we used to construct the formal interpolation. -/
theorem uniform_taylor_weights {A : Type*} (t : I → K) (distinct : Function.Injective t)
    (z : A → I → S K) (m : I → ℕ) (centers : ∀ a i, (z a i).constantCoeff = t i)
    (F : A → Polynomial (S K) →ₗ[S K] S K) (F₀ : Polynomial K →ₗ[K] K)
    (vanish : ∀ a p, product (z a) m ∣ p → F a p = 0)
    (vanish₀ : ∀ p, product t m ∣ p → F₀ p = 0)
    (reduction : ∀ a p, (F a p).constantCoeff = F₀ (p.map (PowerSeries.constantCoeff (R := K)))) :
    ∃ (w : A → JetIndex m → S K) (w₀ : JetIndex m → K),
      (∀ a p, F a p = ∑ e, w a e * allJets (z a) m p e) ∧
      (∀ p, F₀ p = ∑ e, w₀ e * allJets t m p e) ∧
      ∀ a e, (w a e).constantCoeff = w₀ e := by
  classical
  have hunit : ∀ i j, i ≠ j → IsUnit (t i - t j) :=
    fun i j ne => (sub_ne_zero.mpr (distinct.ne ne)).isUnit
  obtain ⟨w₀,exact₀,unique₀⟩ := functional_has_unique_taylor_weights t m hunit F₀ vanish₀
  choose w exactW using fun a => (functional_has_unique_taylor_weights (z a) m
    (formal_unit_differences t (z a) distinct (centers a)) (F a) (vanish a)).exists
  refine ⟨w,w₀,exactW,exact₀,fun a e => congrFun (unique₀ (fun j => (w a j).constantCoeff) ?_) e⟩
  intro p
  let pLift : Polynomial (S K) := p.map PowerSeries.C
  have liftBack : pLift.map (PowerSeries.constantCoeff (R := K)) = p := by
    change (p.map PowerSeries.C).map (PowerSeries.constantCoeff (R := K)) = p
    rw [Polynomial.map_map]
    have id : (PowerSeries.constantCoeff (R := K)).comp PowerSeries.C = RingHom.id K :=
      RingHom.ext constantCoeff_C_leftInverse
    rw [id, Polynomial.map_id]
  have compare := congrArg (PowerSeries.constantCoeff (R := K)) (exactW a pLift)
  rw [reduction, liftBack] at compare
  simp only [map_sum, map_mul, allJets_constantCoeff t (z a) m (centers a), liftBack] at compare
  exact compare

private theorem derivative_eval_eq_factorial {R : Type*} [CommRing R] (r : R)
    (p : Polynomial R) (j : ℕ) :
    ((derivative^[j]) p).eval r = (j.factorial : R) * (taylor r p).coeff j := by
  have poly := congrFun (factorial_smul_hasseDeriv (R:=R) j) p
  have val := congrArg (fun f : Polynomial R => f.eval r) poly
  change (j.factorial • (hasseDeriv j p)).eval r = ((derivative^[j]) p).eval r at val
  rw [eval_smul,← Nat.cast_smul_eq_nsmul R,smul_eq_mul] at val
  rw [taylor_coeff]
  exact val.symm

/-- The manuscript's ordinary derivative normalization, rather than
divided derivatives; the frozen coefficient equalities are retained. -/
theorem uniform_derivative_weights [CharZero K] {A : Type*} (t : I → K) (distinct : Function.Injective t)
    (z : A → I → S K) (m : I → ℕ) (centers : ∀ a i, (z a i).constantCoeff = t i)
    (F : A → Polynomial (S K) →ₗ[S K] S K) (F₀ : Polynomial K →ₗ[K] K)
    (vanish : ∀ a p, product (z a) m ∣ p → F a p = 0)
    (vanish₀ : ∀ p, product t m ∣ p → F₀ p = 0)
    (reduction : ∀ a p, (F a p).constantCoeff = F₀ (p.map (PowerSeries.constantCoeff (R := K)))) :
    ∃ (w : A → (i : I) → Fin (m i) → S K) (w₀ : (i : I) → Fin (m i) → K),
      (∀ a p, F a p = ∑ i, ∑ j : Fin (m i), w a i j * ((derivative^[j.val]) p).eval (z a i)) ∧
      (∀ p, F₀ p = ∑ i, ∑ j : Fin (m i), w₀ i j * ((derivative^[j.val]) p).eval (t i)) ∧
      ∀ a i j, (w a i j).constantCoeff = w₀ i j := by
  classical
  obtain ⟨w,w₀,expands,expands₀,frozen⟩ := uniform_taylor_weights t distinct z m centers F F₀ vanish vanish₀ reduction
  let invFac (j : ℕ) : K := (j.factorial : K)⁻¹
  have factUnit (j : ℕ) : invFac j * (j.factorial : K) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have formalFactUnit (j : ℕ) : PowerSeries.C (invFac j) * (j.factorial : S K) = 1 := by
    rw [← map_natCast (PowerSeries.C (R := K)), ← map_mul, factUnit, map_one]
  refine ⟨fun a i j => w a ⟨i,j⟩ * PowerSeries.C (invFac j.val),
    fun i j => w₀ ⟨i,j⟩ * invFac j.val,?_,?_,?_⟩
  · intro a p
    rw [expands, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [derivative_eval_eq_factorial, ← mul_assoc, mul_assoc (w a ⟨i,j⟩),
      formalFactUnit, mul_one]
    rfl
  · intro p
    rw [expands₀, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [derivative_eval_eq_factorial, ← mul_assoc, mul_assoc (w₀ ⟨i,j⟩), factUnit, mul_one]
    rfl
  · intro a i j
    rw [map_mul, PowerSeries.constantCoeff_C, frozen]

end

end KiwiLean.R402.FormalHermiteWeights
