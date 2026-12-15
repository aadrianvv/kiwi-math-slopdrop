module

public import KiwiLean.R401.CartesianNewtonRank
public import KiwiLean.R401.ApolarAlgebra

@[expose] public section

/-!
# R401 §6: actual apolar Artinian quotients from the Cartesian points

Use the top-degree trace that sums evaluations at the chart points.
The complementary pairing is the ordinary dot product of the two
evaluation vectors. Once the complementary evaluation is onto, testing
at coordinate vectors shows that the apolar kernel is exactly the
kernel of the evaluation in the chosen degree. The checked Cartesian
rank therefore gives all the desired Hilbert entries in the first
half, on the true graded Artinian quotient.

This file realizes the profile of any specified finite downward
closed exponent set. It does not assume that the required sizes were
already realized by an algebra.
-/

namespace KiwiLean.R401.CartesianApolar

open scoped BigOperators
open Module MvPolynomial
open CartesianNewton CartesianNewtonRank ApolarTrace ApolarAlgebra PencilNecessity

noncomputable section

variable {K σ : Type*} [Field K] [Fintype σ]

/-- Restrict the actual homogeneous evaluation map to degree r. -/
def degreeEvaluation (K : Type*) [Field K] (U : Finset (Exponent σ)) (r : ℕ) :
    H (Option σ) K r →ₗ[K] (U → K) :=
  (evaluation K U).domRestrict (H (Option σ) K r)

omit [Fintype σ] in
theorem range_degreeEvaluation (U : Finset (Exponent σ)) (r : ℕ) :
    (degreeEvaluation K U r).range = evaluationPiece K U r :=
  LinearMap.range_domRestrict _ _

omit [Fintype σ] in
theorem degreeEvaluation_surjective (U : Finset (Exponent σ)) (r : ℕ)
    (full : evaluationPiece K U r = ⊤) : Function.Surjective (degreeEvaluation K U r) := by
  rw [← LinearMap.range_eq_top,range_degreeEvaluation]
  exact full

/-- The sum of the evaluations at the actual projective points. -/
def sumCoordinates (K : Type*) [Field K] (U : Finset (Exponent σ)) : (U → K) →ₗ[K] K where
  toFun f := ∑ a, f a
  map_add' f g := Finset.sum_add_distrib
  map_smul' c f := by
    change (∑ a, c*f a) = c*(∑ a, f a)
    rw [Finset.mul_sum]

/-- The top functional is the sum of evaluations, as used by the
point inverse system. -/
def pointTop (K : Type*) [Field K] (U : Finset (Exponent σ)) (d : ℕ) :
    H (Option σ) K d →ₗ[K] K :=
  (sumCoordinates K U).comp (degreeEvaluation K U d)

omit [Fintype σ] in
theorem pointTrace_mul (U : Finset (Exponent σ)) {d r : ℕ} (inside : r ≤ d)
    (p : H (Option σ) K r) (q : H (Option σ) K (d-r)) :
    extendTop (pointTop K U d) (p.val * q.val) =
      ∑ a, degreeEvaluation K U r p a * degreeEvaluation K U (d-r) q a := by
  let f : H (Option σ) K d := ⟨p.val*q.val,by
    have mul := IsHomogeneous.mul p.property q.property
    rwa [Nat.add_sub_of_le inside] at mul⟩
  change extendTop (pointTop K U d) f.val = _
  rw [extendTop_at_top]
  change (∑ a : U, MvPolynomial.eval (point K a.val) (p.val*q.val)) =
    ∑ a : U, MvPolynomial.eval (point K a.val) p.val * MvPolynomial.eval (point K a.val) q.val
  exact Finset.sum_congr rfl (fun _ _ => map_mul _ _ _)

omit [Fintype σ] in
/-- Surjectivity of complementary evaluation lets us test the trace
against each individual point coordinate. -/
theorem pointPairing_ker_eq_eval_ker (U : Finset (Exponent σ)) {d r : ℕ} (inside : r ≤ d)
    (full : evaluationPiece K U (d-r) = ⊤) :
    (degreePairing (pointTop K U d) r).ker = (degreeEvaluation K U r).ker := by
  classical
  ext p
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro vanishes
    ext a
    let mark : U → K := fun b => if b=a then 1 else 0
    obtain ⟨q,hq⟩ := degreeEvaluation_surjective U (d-r) full mark
    have tested := DFunLike.congr_fun vanishes q
    change extendTop (pointTop K U d) (p.val*q.val) = 0 at tested
    rw [pointTrace_mul U inside p q,hq] at tested
    rw [Finset.sum_eq_single a] at tested
    · simpa [mark] using tested
    · intro b _ hb
      have zero : mark b = 0 := by simp [mark,hb]
      rw [zero,mul_zero]
    · simp
  · intro evalZero
    apply LinearMap.ext
    intro q
    change extendTop (pointTop K U d) (p.val*q.val) = 0
    rw [pointTrace_mul U inside p q,evalZero]
    simp

/-- The actual degree-r quotient size is the exact Newton count if
the complementary degree sees all points. -/
theorem pointQuotient_grade_finrank {d r : ℕ}
    (good : ∀ a, 0<a → a≤d → (a : K) ≠ 0)
    (U : Finset (Exponent σ)) (closed : DownwardClosed U) (inside : r ≤ d)
    (allComplementary : ∀ a ∈ U, a.degree ≤ d-r) :
    finrank K (grade (pointTop K U d) r) = (low U r).card := by
  have full := evaluationPiece_top good U closed (d-r) (Nat.sub_le _ _) allComplementary
  rw [grade_finrank,apolar_quotientPiece_finrank,
    ← (degreePairing (pointTop K U d) r).quotKerEquivRange.finrank_eq,
    pointPairing_ker_eq_eval_ker U inside full,
    (degreeEvaluation K U r).quotKerEquivRange.finrank_eq,range_degreeEvaluation]
  exact evaluation_rank_eq_low_card good U closed r inside

/-- An actual standard graded Artinian apolar quotient whose first-half
entries are the prescribed Cartesian counts. This simultaneously
realizes every entry through the chosen top rank index j for this U. -/
theorem realized_cartesian_hilbert_function {d j : ℕ}
    (good : ∀ a, 0<a → a≤d → (a : K) ≠ 0)
    (U : Finset (Exponent σ)) (closed : DownwardClosed U) (nonempty : U.Nonempty)
    (half : 2*j ≤ d) (allDegreeJ : ∀ a ∈ U, a.degree ≤ j) :
    let top := pointTop K U d
    IsArtinianRing (AlgebraOf top) ∧ Nonempty (GradedAlgebra (grade top)) ∧
      ∃ S : GradedSource K (AlgebraOf top) d, S.piece (d+1) = ⊥ ∧
        ∀ r, r≤j → finrank K (S.piece r) = (low U r).card := by
  intro top
  have rank (r : ℕ) (rj : r ≤ j) : finrank K (grade top r) = (low U r).card :=
    pointQuotient_grade_finrank good U closed (by omega)
      (fun a ha => (allDegreeJ a ha).trans (by omega))
  have lowAll : low U j = U := Finset.filter_true_of_mem allDegreeJ
  have positive : 0 < finrank K (grade top j) := by
    rw [rank j le_rfl,lowAll]
    exact Finset.card_pos.mpr nonempty
  have nonzero : top ≠ 0 := top_ne_zero_of_positive_grade top j positive
  exact ⟨algebra_artinian top,⟨standardGrading top⟩,gradedSource top nonzero,
    grade_above top (Nat.lt_succ_self d),rank⟩

end

end KiwiLean.R401.CartesianApolar
