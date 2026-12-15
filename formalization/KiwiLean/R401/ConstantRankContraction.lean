module

public import KiwiLean.R401.ConstantRankKernelSection
public import KiwiLean.R401.ContractionJet
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-!
# R401: the constant-rank pencil supplies the contraction jet

Represent the fixed initial subspace by the columns of B. The family
`(X + tY)^a B` has the prescribed kernel section at any base point
where its specialized rank is its generic rank. This file connects
that section to the contraction inclusion, without assuming the
first-order lift as a separate input.
-/

namespace KiwiLean.R401.ConstantRankContraction

open scoped Polynomial
open Matrix Polynomial KernelSection ContractionJet

noncomputable section

variable {K m n o : Type*} [Field K]

/-- Matrix entries of the one-parameter pencil `X + tY`. -/
def linearPencil (X Y : Matrix m m K) : Matrix m m K[X] :=
  fun i j => Polynomial.C (X i j) + Polynomial.C (Y i j) * Polynomial.X

/-- Domain coordinates given by B keep the section in the original
source subspace throughout the deformation. -/
def restrictedPencil [Fintype m] [DecidableEq m]
    (X Y : Matrix m m K) (B : Matrix m n K) (a : ℕ) : Matrix m n K[X] :=
  linearPencil X Y ^ a * B.map Polynomial.C

private theorem matrixCoeff_linearPencil_zero (X Y : Matrix m m K) :
    matrixCoeff (linearPencil X Y) 0 = X := by
  ext i j
  simp [linearPencil, matrixCoeff]

private theorem matrixCoeff_linearPencil_one (X Y : Matrix m m K) :
    matrixCoeff (linearPencil X Y) 1 = Y := by
  ext i j
  simp [linearPencil, matrixCoeff, Polynomial.coeff_C]

private theorem matrixCoeff_C_zero (B : Matrix m n K) :
    matrixCoeff (B.map Polynomial.C) 0 = B := by
  ext i j
  exact Polynomial.coeff_C_zero

private theorem matrixCoeff_C_one (B : Matrix m n K) :
    matrixCoeff (B.map Polynomial.C) 1 = 0 := by
  ext i j
  exact Polynomial.coeff_C_of_ne_zero (by decide)

private theorem matrixCoeff_mul_zero [Fintype n] (A : Matrix m n K[X]) (B : Matrix n o K[X]) :
    matrixCoeff (A * B) 0 = matrixCoeff A 0 * matrixCoeff B 0 := by
  ext i j
  exact RingHom.map_matrix_mul A B i j (Polynomial.constantCoeff (R := K))

private theorem matrixCoeff_pow_zero [Fintype m] [DecidableEq m] (A : Matrix m m K[X]) (a : ℕ) :
    matrixCoeff (A ^ a) 0 = matrixCoeff A 0 ^ a := by
  induction a with
  | zero =>
    rw [pow_zero, pow_zero]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, matrixCoeff, h]
  | succ a ih =>
    rw [pow_succ, matrixCoeff_mul_zero, ih, pow_succ]

theorem restrictedPencil_at_zero [Fintype m] [DecidableEq m]
    (X Y : Matrix m m K) (B : Matrix m n K) (a : ℕ) :
    matrixCoeff (restrictedPencil X Y B a) 0 = X ^ a * B := by
  rw [restrictedPencil, matrixCoeff_mul_zero, matrixCoeff_pow_zero,
    matrixCoeff_linearPencil_zero, matrixCoeff_C_zero]

private def vectorJet (v : n → K[X]) : (n → K) × (n → K) :=
  (vectorCoeff v 0, vectorCoeff v 1)

private theorem vectorJet_linearPencil [Fintype m] (X Y : Matrix m m K) (v : m → K[X]) :
    vectorJet (linearPencil X Y *ᵥ v) =
      firstJet X.mulVecLin Y.mulVecLin (vectorJet v) := by
  unfold vectorJet firstJet
  rw [vectorCoeff_mulVec_zero, vectorCoeff_mulVec_one, matrixCoeff_linearPencil_zero,
    matrixCoeff_linearPencil_one, add_comm]
  rfl

private theorem vectorJet_power [Fintype m] [DecidableEq m]
    (X Y : Matrix m m K) (a : ℕ) (v : m → K[X]) :
    vectorJet (linearPencil X Y ^ a *ᵥ v) =
      (firstJet X.mulVecLin Y.mulVecLin)^[a] (vectorJet v) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, vectorJet_linearPencil, ih,
      Function.iterate_succ_apply']

private theorem vectorJet_constMatrix [Fintype n] (B : Matrix m n K) (v : n → K[X]) :
    vectorJet (B.map Polynomial.C *ᵥ v) =
      (B *ᵥ (vectorJet v).1, B *ᵥ (vectorJet v).2) := by
  unfold vectorJet
  rw [vectorCoeff_mulVec_zero, vectorCoeff_mulVec_one, matrixCoeff_C_zero,
    matrixCoeff_C_one, Matrix.zero_mulVec, add_zero]

private theorem vectorJet_lift (v0 v1 : n → K) :
    vectorJet (fun j => Polynomial.C (v0 j) + Polynomial.C (v1 j) * Polynomial.X) = (v0, v1) := by
  apply Prod.ext <;> funext j <;>
    simp [vectorJet, vectorCoeff, Polynomial.coeff_C]

/-- The actual constant-rank matrix family supplies a lift of every
base kernel value through the fixed input coordinates. -/
theorem firstOrderLift_of_genericRank [Fintype m] [DecidableEq m] [Fintype n]
    (X Y : Matrix m m K) (B : Matrix m n K) (a : ℕ)
    (rankGood : (fractionMatrix (restrictedPencil X Y B a)).rank ≤ (X ^ a * B).rank)
    {v0 : n → K} (kernelAtZero : (X ^ a * B) *ᵥ v0 = 0) :
    ∃ v1 : n → K,
      (firstJet X.mulVecLin Y.mulVecLin)^[a] (B *ᵥ v0, B *ᵥ v1) = (0, 0) := by
  let A := restrictedPencil X Y B a
  have A0 : matrixCoeff A 0 = X ^ a * B := restrictedPencil_at_zero X Y B a
  obtain ⟨S⟩ := exists_regular_kernel_section A (by rwa [A0]) v0 (by rwa [A0])
  let v1 := S.linearTerm
  let v : n → K[X] := fun j => Polynomial.C (v0 j) + Polynomial.C (v1 j) * Polynomial.X
  have hJet : vectorJet v = (v0, v1) := vectorJet_lift v0 v1
  obtain ⟨h0, h1⟩ := S.jet_kernel
  have productJet : vectorJet (A *ᵥ v) = (0, 0) := by
    apply Prod.ext
    · change vectorCoeff (A *ᵥ v) 0 = 0
      rw [vectorCoeff_mulVec_zero, show vectorCoeff v 0 = v0 from congrArg Prod.fst hJet]
      exact h0
    · change vectorCoeff (A *ᵥ v) 1 = 0
      rw [vectorCoeff_mulVec_one, show vectorCoeff v 0 = v0 from congrArg Prod.fst hJet,
        show vectorCoeff v 1 = v1 from congrArg Prod.snd hJet]
      exact h1
  change vectorJet ((linearPencil X Y ^ a * B.map Polynomial.C) *ᵥ v) = (0, 0) at productJet
  rw [← Matrix.mulVec_mulVec, vectorJet_power, vectorJet_constMatrix, hJet] at productJet
  exact ⟨v1, productJet⟩

/-- Over an infinite field every nonzero polynomial pivot has a nonzero
specialization. Thus a bound on the actual ranks along the pencil
is also a bound on generic rank. -/
theorem generic_rank_le_of_evaluation_bound [Infinite K] [Fintype m] [Fintype n]
    (A : Matrix m n K[X]) {r : ℕ}
    (rankBound : ∀ t : K, (matrixEval A t).rank ≤ r) :
    (fractionMatrix A).rank ≤ r := by
  classical
  obtain ⟨rows, cols, fracPivot⟩ := exists_rank_minor (fractionMatrix A)
  let P := A.submatrix rows cols
  let Q : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
  have nonzero : P.det ≠ 0 := by
    intro hp
    apply fracPivot
    change (Q.mapMatrix P).det = 0
    rw [← Q.map_det, hp, map_zero]
  have someValue : ∃ t : K, P.det.eval t ≠ 0 := by
    by_contra! zeroEverywhere
    exact nonzero (Polynomial.zero_of_eval_zero P.det zeroEverywhere)
  obtain ⟨t, ht⟩ := someValue
  have pivotAt : ((matrixEval A t).submatrix rows cols).det ≠ 0 := by
    change ((Polynomial.evalRingHom t).mapMatrix P).det ≠ 0
    rw [← (Polynomial.evalRingHom t).map_det]
    exact ht
  have fullAtT := rank_at_point_eq_of_pivot A rows cols (by rw [Fintype.card_fin]) t pivotAt
  rw [← fullAtT]
  exact rankBound t

private theorem mulVecLin_pow [Fintype m] [DecidableEq m] (X : Matrix m m K) (a : ℕ) :
    X.mulVecLin ^ a = (X ^ a).mulVecLin := by
  induction a with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.mulVecLin_one]
    rfl
  | succ a ih =>
    rw [pow_succ, ih, pow_succ, Matrix.mulVecLin_mul]
    rfl

/-- In coordinates, the actual pivot construction furnishes the
previously conditional contraction-slice inclusion. The rank premise
is precisely the local constant-rank one; the scalar premise permits
cancellation of the positive contraction length in the field. -/
theorem contracts_kernel_slice_of_genericRank [Fintype m] [DecidableEq m] [Fintype n]
    (X Y : Matrix m m K) (commute : Commute X Y) (B : Matrix m n K)
    {a : ℕ} (aPositive : 0 < a) (scalarNonzero : (a : K) ≠ 0)
    (rankGood : (fractionMatrix (restrictedPencil X Y B a)).rank ≤ (X ^ a * B).rank) :
    let R := LinearMap.range B.mulVecLin
    R.map (X.mulVecLin ^ (a - 1)) ⊓ LinearMap.ker X.mulVecLin ≤
      (R.map (X.mulVecLin ^ a) ⊓ LinearMap.ker X.mulVecLin).comap Y.mulVecLin := by
  dsimp only
  have commuteLin : Commute X.mulVecLin Y.mulVecLin := by
    change X.mulVecLin.comp Y.mulVecLin = Y.mulVecLin.comp X.mulVecLin
    rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, commute.eq]
  apply contracts_kernel_slice commuteLin _ aPositive scalarNonzero
  intro g0 hg0 dead
  obtain ⟨v0, hv0⟩ := hg0
  have value : B *ᵥ v0 = g0 := hv0
  have matrixDead : (X ^ a * B) *ᵥ v0 = 0 := by
    rw [← Matrix.mulVec_mulVec, value]
    rw [mulVecLin_pow] at dead
    exact dead
  obtain ⟨v1, firstJetKernel⟩ := firstOrderLift_of_genericRank X Y B a rankGood matrixDead
  rw [value] at firstJetKernel
  exact ⟨B *ᵥ v1, ⟨v1, rfl⟩, firstJetKernel⟩

/-- Form of the contraction step when the base matrix has maximal rank
among the actual points of the pencil. -/
theorem contracts_kernel_slice_of_maxRank [Infinite K] [Fintype m] [DecidableEq m] [Fintype n]
    (X Y : Matrix m m K) (commute : Commute X Y) (B : Matrix m n K)
    {a : ℕ} (aPositive : 0 < a) (scalarNonzero : (a : K) ≠ 0)
    (baseRankMax : ∀ t : K, (matrixEval (restrictedPencil X Y B a) t).rank ≤ (X ^ a * B).rank) :
    let R := LinearMap.range B.mulVecLin
    R.map (X.mulVecLin ^ (a - 1)) ⊓ LinearMap.ker X.mulVecLin ≤
      (R.map (X.mulVecLin ^ a) ⊓ LinearMap.ker X.mulVecLin).comap Y.mulVecLin :=
  contracts_kernel_slice_of_genericRank X Y commute B aPositive scalarNonzero
    (generic_rank_le_of_evaluation_bound _ baseRankMax)

end

end KiwiLean.R401.ConstantRankContraction
