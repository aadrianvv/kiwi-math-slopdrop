module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# R402 §5: first-order lifting at a maximal-rank cut

A family of linear maps of polynomial dependence has a first-order lift
of each kernel vector at a maximum-rank parameter. If the derivative of
a kernel vector escaped the image at zero, divide its column by the
parameter. At zero the resulting column extends an independent image
basis, so a polynomial minor remains nonzero at some nonzero parameter.
That would increase rank, contradicting maximality.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedSurfaceRankDerivative

open Finset
open scoped BigOperators Polynomial

noncomputable section

variable {K E F : Type*} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]

/-- Evaluation of a vector-valued polynomial family of columns. -/
def evaluateColumns {ι : Type*} (coeff : ℕ → ι → F) (N : ℕ) (s : K) (j : ι) : F :=
  ∑ m ∈ range (N + 1), s ^ m • coeff m j

@[simp] theorem evaluateColumns_zero {ι : Type*} (coeff : ℕ → ι → F) (N : ℕ) (i : ι) :
    evaluateColumns coeff N (0 : K) i = coeff 0 i := by
  rw [evaluateColumns, sum_range_succ']
  simp

/-- If a polynomial tuple is independent at zero, a nonzero parameter also
gives independent columns, by the nonzero determinant of a coordinate minor. -/
theorem exists_independent_eval_ne_zero [Infinite K] {ι : Type*} [Fintype ι]
    (coeff : ℕ → ι → F) (N : ℕ) (independent : LinearIndependent K (coeff 0)) :
    ∃ s : K, s ≠ 0 ∧ LinearIndependent K (evaluateColumns coeff N s) := by
  classical
  let c := Finsupp.linearCombination K (coeff 0)
  obtain ⟨read, hread⟩ := c.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_finsuppLinearCombination.mp independent))
  have coordinate (i : ι) : read (coeff 0 i) = Finsupp.single i 1 := by
    have v := DFunLike.congr_fun hread (Finsupp.single i (1 : K))
    change read (c (Finsupp.single i 1)) = Finsupp.single i 1 at v
    simpa [c, Finsupp.linearCombination_single] using v
  let M : Matrix ι ι K[X] := fun i j =>
    ∑ m ∈ range (N + 1), Polynomial.monomial m (read (coeff m j) i)
  have eval_entry (s : K) (i j : ι) :
      (Polynomial.evalRingHom s).mapMatrix M i j = read (evaluateColumns coeff N s j) i := by
    change (M i j).eval s = read (evaluateColumns coeff N s j) i
    simp only [M, evaluateColumns, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
      map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
  have eval_zero : (Polynomial.evalRingHom (0 : K)).mapMatrix M = 1 := by
    ext i j
    rw [eval_entry, evaluateColumns_zero, coordinate, Finsupp.single_apply, Matrix.one_apply]
    simp [eq_comm]
  have det_zero : M.det.eval 0 = 1 := by
    change Polynomial.evalRingHom (0 : K) M.det = 1
    rw [RingHom.map_det, eval_zero, Matrix.det_one]
  have det_nonzero : M.det ≠ 0 := fun eq => by simp [eq] at det_zero
  have valid : ∃ s : K, s ≠ 0 ∧ M.det.eval s ≠ 0 := by
    by_contra! none
    have dead := Polynomial.zero_of_eval_zero (Polynomial.X * M.det) (fun s => by
      rw [Polynomial.eval_mul, Polynomial.eval_X]
      by_cases hs : s = 0
      · rw [hs, zero_mul]
      · rw [none s hs, mul_zero])
    exact mul_ne_zero Polynomial.X_ne_zero det_nonzero dead
  obtain ⟨s, ns, det_s⟩ := valid
  have minor_nonzero : ((Polynomial.evalRingHom s).mapMatrix M).det ≠ 0 := by
    rwa [← RingHom.map_det]
  have columns := Matrix.linearIndependent_cols_of_det_ne_zero minor_nonzero
  let toCoordinates : F →ₗ[K] (ι → K) :=
    (Finsupp.linearEquivFunOnFinite K K ι).toLinearMap.comp read
  have named : LinearIndependent K (toCoordinates ∘ evaluateColumns coeff N s) := by
    convert columns using 1
    funext j i
    exact (eval_entry s i j).symm
  exact ⟨s, ns, LinearIndependent.of_comp toCoordinates named⟩

/-- The actual truncated polynomial family of linear maps. -/
def specialize (A : ℕ → E →ₗ[K] F) (N : ℕ) (s : K) : E →ₗ[K] F :=
  ∑ m ∈ range (N + 1), s ^ m • A m

@[simp] theorem specialize_zero (A : ℕ → E →ₗ[K] F) (N : ℕ) :
    specialize A N (0 : K) = A 0 := by
  rw [specialize, sum_range_succ']
  simp

/-- Image containment of the first derivative on the kernel at a
maximal-rank parameter. This is a concrete first-order solution, not an
assumption that a rational lifting family already exists. -/
theorem firstCoefficient_mem_range_of_maximal [Infinite K] [Module.Finite K E]
    (A : ℕ → E →ₗ[K] F) (N : ℕ) (positive : 0 < N)
    (maximal : ∀ s, Module.finrank K (specialize A N s).range ≤ Module.finrank K (A 0).range)
    (v : E) (kernel : A 0 v = 0) :
    A 1 v ∈ (A 0).range := by
  classical
  by_contra escape
  let d := Module.finrank K (A 0).range
  let basis := Module.finBasis K (A 0).range
  have represented (i : Fin d) : ∃ u, A 0 u = (basis i : F) := (basis i).property
  choose u exact_u using represented
  let coeff (m : ℕ) : Fin (d + 1) → F :=
    Fin.cons (if m < N then A (m + 1) v else 0) (fun i => A m (u i))
  have init : coeff 0 = Fin.cons (A 1 v) (fun i => (basis i : F)) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [coeff, positive]
    · simp [coeff, exact_u]
  have independent : LinearIndependent K (coeff 0) := by
    rw [init, linearIndependent_finCons]
    refine ⟨basis.linearIndependent.map' (A 0).range.subtype (A 0).range.ker_subtype, ?_⟩
    exact fun inside => escape (Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact (basis i).property) inside)
  obtain ⟨s, ns, independent_s⟩ := exists_independent_eval_ne_zero coeff N independent
  have eval_succ (i : Fin d) : evaluateColumns coeff N s i.succ = specialize A N s (u i) := by
    simp only [evaluateColumns, coeff, Fin.cons_succ, specialize, LinearMap.sum_apply,
      LinearMap.smul_apply]
  have eval_first : s • evaluateColumns coeff N s 0 = specialize A N s v := by
    have drop :
        evaluateColumns coeff N s 0 = ∑ m ∈ range N, s ^ m • A (m + 1) v := by
      simp only [evaluateColumns, coeff, Fin.cons_zero]
      rw [sum_range_succ]
      simp only [lt_self_iff_false, ite_false, smul_zero, add_zero]
      exact Finset.sum_congr rfl (fun i hi => by simp [mem_range.mp hi])
    rw [drop, smul_sum, specialize, LinearMap.sum_apply, sum_range_succ']
    simp only [LinearMap.smul_apply, kernel, smul_zero, add_zero]
    exact Finset.sum_congr rfl (fun m _ => by rw [smul_smul, pow_succ'])
  have into (i : Fin (d + 1)) : evaluateColumns coeff N s i ∈ (specialize A N s).range := by
    refine Fin.cases ?_ (fun j => ?_) i
    · have restore := congrArg (fun w : F => s⁻¹ • w) eval_first
      rw [smul_smul, inv_mul_cancel₀ ns, one_smul] at restore
      exact restore.symm ▸ (specialize A N s).range.smul_mem s⁻¹ ((specialize A N s).mem_range_self v)
    · rw [eval_succ]
      exact (specialize A N s).mem_range_self _
  let counted (i : Fin (d + 1)) : (specialize A N s).range :=
    ⟨evaluateColumns coeff N s i, into i⟩
  have countedInd : LinearIndependent K counted :=
    LinearIndependent.of_comp (specialize A N s).range.subtype independent_s
  have card := countedInd.fintype_card_le_finrank
  rw [Fintype.card_fin] at card
  exact (Nat.not_succ_le_self d) (card.trans (maximal s))

end

end KiwiLean.R402.FixedSurfaceRankDerivative
