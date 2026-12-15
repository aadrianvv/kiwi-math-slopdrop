module

public import KiwiLean.R401.PencilNormalization
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
# Simultaneous generic rank over an infinite field

Every nonzero multivariable polynomial has a nonzero evaluation.
For a finite list of actual polynomial matrices, choose a maximal-rank
minor from each family and take their product. A point where that
product and any extra nonzero polynomial do not vanish simultaneously
maximizes all the requested ranks.
-/

namespace KiwiLean.R401.GenericRankOpen

open scoped BigOperators Polynomial
open Module Matrix KernelSection ConstantRankContraction GradedPencil PencilHighDegrees PencilNormalization

noncomputable section

variable {K σ ι m n : Type*} [Field K]

private theorem zero_of_forall_eval_fin [Infinite K] (n : ℕ) :
    ∀ p : MvPolynomial (Fin n) K, (∀ x, MvPolynomial.eval x p = 0) → p = 0 := by
  induction n with
  | zero =>
    intro p h
    apply MvPolynomial.ext
    intro d
    have q := h (0 : Fin 0 → K)
    simpa only [Subsingleton.elim d 0, MvPolynomial.eval_zero, AddMonoidAlgebra.coeff_zero] using! q
  | succ n ih =>
    intro p h
    apply (MvPolynomial.finSuccEquiv K n).injective
    apply Polynomial.ext
    intro j
    rw [map_zero, Polynomial.coeff_zero]
    apply ih
    intro x
    let q := Polynomial.map (MvPolynomial.eval x) (MvPolynomial.finSuccEquiv K n p)
    have qzero : q = 0 := by
      apply Polynomial.zero_of_eval_zero
      intro y
      change (Polynomial.map (MvPolynomial.eval x) (MvPolynomial.finSuccEquiv K n p)).eval y = 0
      rw [← MvPolynomial.eval_eq_eval_mv_eval']
      exact h (Fin.cons y x)
    rw [← MvPolynomial.coeff_eval_eq_eval_coeff, show Polynomial.map (MvPolynomial.eval x)
      (MvPolynomial.finSuccEquiv K n p) = q from rfl, qzero, Polynomial.coeff_zero]

/-- No degree or homogeneity restriction is required over an infinite
field: every actual coordinate nonzero polynomial cuts out a proper
closed set. -/
theorem zero_of_all_evaluations [Infinite K] (p : MvPolynomial σ K)
    (h : ∀ x, MvPolynomial.eval x p = 0) : p = 0 := by
  obtain ⟨n, f, injectiveF, q, rfl⟩ := MvPolynomial.exists_fin_rename p
  suffices q = 0 by rw [this, map_zero]
  apply zero_of_forall_eval_fin
  intro v
  obtain ⟨u, rfl⟩ := (Function.factorsThrough_iff _).mp (injectiveF.factorsThrough v)
  simpa only [MvPolynomial.eval_rename] using h u

/-- The maximal specialized rank is attained since the set of ranks
is a nonempty bounded subset of ℕ. -/
private theorem exists_rank_max [Fintype m] [Fintype n] (A : Matrix m n (MvPolynomial σ K)) :
    ∃ x : σ → K, ∀ y : σ → K,
      (A.map (MvPolynomial.eval y)).rank ≤ (A.map (MvPolynomial.eval x)).rank := by
  let R := fun x : σ → K => (A.map (MvPolynomial.eval x)).rank
  let ranks := Set.range R
  have nonemptyRanks : ranks.Nonempty := ⟨R 0, ⟨0, rfl⟩⟩
  have boundedRanks : BddAbove ranks := by
    refine ⟨Fintype.card n, ?_⟩
    rintro r ⟨x,rfl⟩
    exact Matrix.rank_le_card_width _
  obtain ⟨x, hx⟩ : sSup ranks ∈ ranks := Nat.sSup_mem nonemptyRanks boundedRanks
  refine ⟨x, fun y => ?_⟩
  change R y ≤ R x
  exact (le_csSup boundedRanks (Set.mem_range_self y)).trans hx.symm.le

/-- A single coordinate point maximizes every one of the finite
matrix families and also avoids the chosen extra polynomial.
The hypotheses contain no prospective pivot choices. -/
theorem exists_point_maximizing_all_ranks [Infinite K] [Fintype m] [Fintype n] (I : Finset ι)
    (A : ι → Matrix m n (MvPolynomial σ K)) (extra : MvPolynomial σ K) (extraNonzero : extra ≠ 0) :
    ∃ x : σ → K, MvPolynomial.eval x extra ≠ 0 ∧
      ∀ j ∈ I, ∀ y : σ → K,
        ((A j).map (MvPolynomial.eval y)).rank ≤ ((A j).map (MvPolynomial.eval x)).rank := by
  classical
  choose z hmax using fun j => exists_rank_max (A j)
  let M := fun j => (A j).map (MvPolynomial.eval (z j))
  choose rows cols hMinor using fun j => exists_rank_minor (M j)
  let p := fun j => ((A j).submatrix (rows j) (cols j)).det
  have evaluateMinor (j : ι) (x : σ → K) :
      MvPolynomial.eval x (p j) = (((A j).map (MvPolynomial.eval x)).submatrix (rows j) (cols j)).det :=
    (MvPolynomial.eval x).map_det _
  have pNonzero (j : ι) : p j ≠ 0 := by
    intro hz
    have ev := evaluateMinor j (z j)
    rw [hz, map_zero] at ev
    exact hMinor j ev.symm
  let product := extra * ∏ j ∈ I, p j
  have productNonzero : product ≠ 0 :=
    mul_ne_zero extraNonzero (Finset.prod_ne_zero_iff.mpr fun j _ => pNonzero j)
  have point : ∃ x : σ → K, MvPolynomial.eval x product ≠ 0 := by
    by_contra! allZero
    exact productNonzero (zero_of_all_evaluations product allZero)
  obtain ⟨x,hx⟩ := point
  change MvPolynomial.eval x (extra * ∏ j ∈ I, p j) ≠ 0 at hx
  rw [map_mul, map_prod] at hx
  have hxParts := mul_ne_zero_iff.mp hx
  refine ⟨x,hxParts.1,?_⟩
  intro j hj y
  have nonzeroAtX := Finset.prod_ne_zero_iff.mp hxParts.2 j hj
  rw [evaluateMinor] at nonzeroAtX
  calc
    _ ≤ (M j).rank := hmax j y
    _ = (((A j).map (MvPolynomial.eval x)).submatrix (rows j) (cols j)).rank := by
      rw [Matrix.rank_of_det_ne_zero nonzeroAtX, Fintype.card_fin]
    _ ≤ _ := Matrix.rank_submatrix_le _ _ _

section MultiplicationPencils

variable {A κ : Type*} [CommRing A] [Algebra K A]
  [Fintype σ] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The degree-one vector with the given finite coordinates. -/
def coordinatePoint {V : Submodule K A} (vBasis : Basis σ K V) (x : σ → K) : A :=
  ∑ j, x j • (vBasis j : A)

theorem coordinatePoint_mem {V : Submodule K A} (vBasis : Basis σ K V) (x : σ → K) :
    coordinatePoint vBasis x ∈ V :=
  Submodule.sum_mem V fun j _ => V.smul_mem _ (vBasis j).property

@[simp] theorem coordinatePoint_repr {V : Submodule K A} (vBasis : Basis σ K V) (y : V) :
    coordinatePoint vBasis (vBasis.equivFun y) = (y : A) := by
  calc
    _ = V.subtype (∑ j, vBasis.equivFun y j • vBasis j) := by
      simp only [coordinatePoint, map_sum, map_smul, Submodule.subtype_apply]
    _ = _ := by rw [vBasis.sum_equivFun]; rfl

private def multiplicationMatrixLinear (e : Basis m K A) : A →ₗ[K] Matrix m m K :=
  (LinearMap.toMatrix e e).toLinearMap.comp (LinearMap.mul K A)

private theorem multiplicationMatrixLinear_apply (e : Basis m K A) (P : A) :
    multiplicationMatrixLinear e P = multiplicationMatrix e P := by
  apply congrArg (LinearMap.toMatrix e e)
  apply LinearMap.ext
  intro x
  rfl

private theorem multiplicationMatrix_coordinatePoint {V : Submodule K A}
    (e : Basis m K A) (vBasis : Basis σ K V) (x : σ → K) :
    multiplicationMatrix e (coordinatePoint vBasis x) =
      ∑ j, x j • multiplicationMatrix e (vBasis j : A) := by
  simp only [← multiplicationMatrixLinear_apply, coordinatePoint, map_sum, map_smul]

/-- Actual symbolic multiplication matrix for a variable vector in V. -/
def coordinateLinearMatrix {V : Submodule K A} (e : Basis m K A) (vBasis : Basis σ K V) :
    Matrix m m (MvPolynomial σ K) :=
  ∑ j, (MvPolynomial.X j : MvPolynomial σ K) • (multiplicationMatrix e (vBasis j : A)).map
    (MvPolynomial.C : K →+* MvPolynomial σ K)

theorem eval_coordinateLinearMatrix {V : Submodule K A} (e : Basis m K A)
    (vBasis : Basis σ K V) (x : σ → K) :
    (coordinateLinearMatrix e vBasis).map (MvPolynomial.eval x) =
      multiplicationMatrix e (coordinatePoint vBasis x) := by
  rw [multiplicationMatrix_coordinatePoint]
  apply Matrix.ext
  intro i j
  simp only [coordinateLinearMatrix, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C]

/-- Polynomial matrix for a variable multiplication power on the
fixed degree subspace. -/
def coordinatePowerMatrix {R V : Submodule K A} (e : Basis m K A) (rBasis : Basis n K R)
    (vBasis : Basis σ K V) (a : ℕ) : Matrix m n (MvPolynomial σ K) :=
  coordinateLinearMatrix e vBasis ^ a * (LinearMap.toMatrix rBasis e R.subtype).map MvPolynomial.C

theorem eval_coordinatePowerMatrix {R V : Submodule K A} (e : Basis m K A) (rBasis : Basis n K R)
    (vBasis : Basis σ K V) (a : ℕ) (x : σ → K) :
    (coordinatePowerMatrix e rBasis vBasis a).map (MvPolynomial.eval x) =
      multiplicationMatrix e (coordinatePoint vBasis x) ^ a * LinearMap.toMatrix rBasis e R.subtype := by
  rw [coordinatePowerMatrix, Matrix.map_mul]
  have powMap := (MvPolynomial.eval x).mapMatrix.map_pow (coordinateLinearMatrix e vBasis) a
  change ((coordinateLinearMatrix e vBasis)^a).map (MvPolynomial.eval x) =
    ((coordinateLinearMatrix e vBasis).map (MvPolynomial.eval x))^a at powMap
  rw [powMap, eval_coordinateLinearMatrix]
  congr 1
  apply Matrix.ext
  intro i j
  exact MvPolynomial.eval_C _

/-- A common point maximizing the actual multiplication ranks on V,
with room for one further nonvanishing polynomial. -/
theorem exists_direction_maximizing_actual_powers [Infinite K] {R V : Submodule K A} (e : Basis m K A)
    (rBasis : Basis n K R) (vBasis : Basis σ K V) (I : Finset ℕ)
    (extra : MvPolynomial σ K) (extraNonzero : extra ≠ 0) :
    ∃ x : σ → K, MvPolynomial.eval x extra ≠ 0 ∧ ∀ a ∈ I, ∀ Y ∈ V,
      (multiplicationMatrix e Y ^ a * LinearMap.toMatrix rBasis e R.subtype).rank ≤
        (multiplicationMatrix e (coordinatePoint vBasis x) ^ a *
          LinearMap.toMatrix rBasis e R.subtype).rank := by
  obtain ⟨x, hx, maximal⟩ := exists_point_maximizing_all_ranks I
    (coordinatePowerMatrix e rBasis vBasis) extra extraNonzero
  refine ⟨x,hx,?_⟩
  intro a ha Y hY
  have maxHere := maximal a ha (vBasis.equivFun ⟨Y, hY⟩)
  rw [eval_coordinatePowerMatrix, eval_coordinatePowerMatrix, coordinatePoint_repr] at maxHere
  exact maxHere

private theorem multiplicationMatrix_add_smul (e : Basis m K A) (P Y : A) (s : K) :
    multiplicationMatrix e (P+s • Y) = multiplicationMatrix e P + s • multiplicationMatrix e Y := by
  simp only [← multiplicationMatrixLinear_apply, map_add, map_smul]

/-- Evaluating the restricted pencil is exactly taking a power of
multiplication at the specialized vector. -/
theorem eval_gradedPencilMatrix {R : Submodule K A} (e : Basis m K A)
    (rBasis : Basis n K R) (P Y : A) (a : ℕ) (s : K) :
    matrixEval (gradedPencilMatrix e rBasis P Y a) s =
      multiplicationMatrix e (P+s • Y) ^ a * LinearMap.toMatrix rBasis e R.subtype := by
  rw [matrixEval, gradedPencilMatrix, restrictedPencil, Matrix.map_mul]
  let E := Polynomial.evalRingHom s
  let L := linearPencil (multiplicationMatrix e P) (multiplicationMatrix e Y)
  have powMap := E.mapMatrix.map_pow L a
  change (L^a).map E = (L.map E)^a at powMap
  rw [powMap]
  have linearMap : L.map E = multiplicationMatrix e P + s • multiplicationMatrix e Y := by
    apply Matrix.ext
    intro i j
    change (Polynomial.C ((multiplicationMatrix e P) i j) +
      Polynomial.C ((multiplicationMatrix e Y) i j) * Polynomial.X).eval s =
        (multiplicationMatrix e P) i j + s * (multiplicationMatrix e Y) i j
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_X, mul_comm s]
  rw [linearMap, ← multiplicationMatrix_add_smul]
  congr 1
  apply Matrix.ext
  intro i j
  exact Polynomial.eval_C

/-- A single genuine base point in V has the generic-rank property
along every direction in V and at every requested exponent. This is
the form consumed by the exact R401 cost/gain certificate. -/
theorem exists_basepoint_all_pencil_ranks [Infinite K] {R V : Submodule K A} (e : Basis m K A)
    (rBasis : Basis n K R) (vBasis : Basis σ K V) (I : Finset ℕ)
    (extra : MvPolynomial σ K) (extraNonzero : extra ≠ 0) :
    ∃ x : σ → K, MvPolynomial.eval x extra ≠ 0 ∧ ∀ a ∈ I, ∀ Y ∈ V,
      let P := coordinatePoint vBasis x
      (fractionMatrix (gradedPencilMatrix e rBasis P Y a)).rank ≤
        (matrixCoeff (gradedPencilMatrix e rBasis P Y a) 0).rank := by
  obtain ⟨x,hx,maximal⟩ := exists_direction_maximizing_actual_powers e rBasis vBasis I extra extraNonzero
  refine ⟨x,hx,?_⟩
  intro a ha Y hY
  let P := coordinatePoint vBasis x
  change (fractionMatrix (gradedPencilMatrix e rBasis P Y a)).rank ≤ _
  apply generic_rank_le_of_evaluation_bound
  intro s
  rw [eval_gradedPencilMatrix, gradedPencilMatrix, restrictedPencil_at_zero]
  exact maximal a ha (P+s • Y) (V.add_mem (coordinatePoint_mem vBasis x) (V.smul_mem s hY))

private theorem multiplication_power_rank_eq {R : Submodule K A} (e : Basis m K A)
    (rBasis : Basis n K R) (X : A) (a : ℕ) :
    (multiplicationMatrix e X ^ a * LinearMap.toMatrix rBasis e R.subtype).rank =
      finrank K (R.map (LinearMap.mulLeft K (X ^ a))) := by
  have expanded : multiplicationMatrix e X ^ a * LinearMap.toMatrix rBasis e R.subtype =
      LinearMap.toMatrix rBasis e ((LinearMap.mulLeft K (X ^ a)).comp R.subtype) :=
    (restrictedPencil_at_zero (multiplicationMatrix e X) (multiplicationMatrix e X)
      (LinearMap.toMatrix rBasis e R.subtype) a).symm.trans (gradedPencilMatrix_at_zero e rBasis X X a)
  rw [expanded, Matrix.rank_eq_finrank_range_toLin _ e rBasis, Matrix.toLin_toMatrix]
  change finrank K ((LinearMap.mulLeft K (X ^ a)).domRestrict R).range = _
  rw [LinearMap.range_domRestrict]

/-- Choose the actual X that simultaneously maximizes all selected
contraction dimensions of R_t and gives x₀=1. A nonzero top contraction
is possible by polarization; because its power is on the finite list,
the simultaneously rank-maximizing vector itself has nonzero top
contraction. No assumption of rational genericity is left on X. -/
theorem exists_normalized_direction_maximizing_powers [Infinite K] [FiniteDimensional K A]
    {R V socle : Submodule K A} (e : Basis m K A) (vBasis : Basis σ K V)
    (P : A) (t mDegree D : ℕ) (rBasis : Basis n K (residualImage K R P t))
    (I : Finset ℕ) (topInList : mDegree ∈ I) (mPositive : 0 < mDegree)
    (castNonzero : ∀ r, 0 < r → r ≤ mDegree → (r : K) ≠ 0)
    (topPairing : residualImage K R P t * V ^ mDegree ≠ ⊥)
    (topContained : residualImage K R P t * V ^ mDegree ≤ socle)
    (socleDimension : finrank K socle = 1) :
    ∃ X ∈ V, certificateCounts K R P X t mDegree D 0 = 1 ∧ ∀ a ∈ I, ∀ Y ∈ V,
      finrank K ((residualImage K R P t).map (LinearMap.mulLeft K (Y ^ a))) ≤
        finrank K ((residualImage K R P t).map (LinearMap.mulLeft K (X ^ a))) := by
  let Rt := residualImage K R P t
  obtain ⟨x, _, maximal⟩ := exists_direction_maximizing_actual_powers e rBasis vBasis I
    (1 : MvPolynomial σ K) one_ne_zero
  let X := coordinatePoint vBasis x
  have hX : X ∈ V := coordinatePoint_mem vBasis x
  have actualMax (a : ℕ) (ha : a ∈ I) (Y : A) (hY : Y ∈ V) :
      finrank K (Rt.map (LinearMap.mulLeft K (Y^a))) ≤
        finrank K (Rt.map (LinearMap.mulLeft K (X^a))) := by
    simpa only [multiplication_power_rank_eq] using maximal a ha Y hY
  obtain ⟨Y, hY, Ynormalized⟩ := exists_normalized_certificateCounts K R V socle P t mDegree D
    mPositive castNonzero topPairing topContained socleDimension
  rw [certificateCounts, ite_eq_left mPositive, Nat.sub_zero] at Ynormalized
  have oneLe : 1 ≤ finrank K (Rt.map (LinearMap.mulLeft K (X ^ mDegree))) :=
    (le_of_eq Ynormalized.symm).trans (actualMax mDegree topInList Y hY)
  have contained : Rt.map (LinearMap.mulLeft K (X ^ mDegree)) ≤ socle := by
    rintro z ⟨u,hu,rfl⟩
    apply topContained
    change X ^ mDegree * u ∈ Rt * V ^ mDegree
    rw [mul_comm (X ^ mDegree) u]
    exact Submodule.mul_mem_mul hu (Submodule.pow_mem_pow V hX mDegree)
  have atMostOne := (Submodule.finrank_mono contained).trans (le_of_eq socleDimension)
  refine ⟨X,hX,?_,actualMax⟩
  rw [certificateCounts, ite_eq_left mPositive, Nat.sub_zero]
  exact le_antisymm atMostOne oneLe

end MultiplicationPencils

end

end KiwiLean.R401.GenericRankOpen
