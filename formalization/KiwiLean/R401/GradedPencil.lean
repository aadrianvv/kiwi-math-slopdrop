module

public import KiwiLean.R401.ConstantRankContraction
public import KiwiLean.R401.ConstantRankFormalSection
public import KiwiLean.R401.PencilFiltration

@[expose] public section

/-!
# R401 §4: actual graded formal sections and the filtration inequality

Write multiplication by P and X and the inclusion of the given degree
subspace in finite bases. The polynomial family is the corresponding
restricted pencil power. At full generic rank, the regular section
furnishes all its Taylor orders in that same subspace. This discharges
the section-coverage hypothesis of the filtration dimension proof.
-/

namespace KiwiLean.R401.GradedPencil

open scoped Polynomial PowerSeries BigOperators
open Module Matrix KernelSection ConstantRankContraction PencilTaylor PencilFiltration

noncomputable section

variable {K A M N ι κ : Type*} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- Recover the formal series with ambient coefficients in a chosen
subspace or basis, coefficient by coefficient. -/
def coordinatesToSeries [Fintype ι] (e : Basis ι K M) (ambient : M →ₗ[K] A)
    (v : ι → PowerSeries K) : PowerSeries A :=
  PowerSeries.mk fun k => ambient (e.equivFun.symm fun j => PowerSeries.coeff k (v j))

@[simp] theorem coeff_coordinatesToSeries [Fintype ι] (e : Basis ι K M) (ambient : M →ₗ[K] A)
    (v : ι → PowerSeries K) (k : ℕ) :
    PowerSeries.coeff k (coordinatesToSeries e ambient v) =
      ambient (e.equivFun.symm fun j => PowerSeries.coeff k (v j)) :=
  PowerSeries.coeff_mk _ _

private theorem coordinatesToSeries_zero [Fintype ι] (e : Basis ι K M)
    (ambient : M →ₗ[K] A) : coordinatesToSeries e ambient 0 = 0 := by
  apply PowerSeries.ext
  intro k
  rw [coeff_coordinatesToSeries]
  simp only [Pi.zero_apply, map_zero]
  rw [show (fun _ : ι => (0 : K)) = 0 from rfl, map_zero, map_zero]

private theorem coordinatesToSeries_add [Fintype ι] (e : Basis ι K M)
    (ambient : M →ₗ[K] A) (v w : ι → PowerSeries K) :
    coordinatesToSeries e ambient (v + w) =
      coordinatesToSeries e ambient v + coordinatesToSeries e ambient w := by
  apply PowerSeries.ext
  intro k
  rw [map_add, coeff_coordinatesToSeries, coeff_coordinatesToSeries, coeff_coordinatesToSeries]
  have addShape : (fun j => PowerSeries.coeff k ((v + w) j)) =
      (fun j => PowerSeries.coeff k (v j)) + fun j => PowerSeries.coeff k (w j) := by
    funext j
    rw [Pi.add_apply, Pi.add_apply, map_add]
  rw [addShape, map_add, map_add]

private theorem coordinatesToSeries_X_smul [Fintype ι] (e : Basis ι K M)
    (ambient : M →ₗ[K] A) (v : ι → PowerSeries K) :
    coordinatesToSeries e ambient ((PowerSeries.X (R := K)) • v) =
      PowerSeries.X * coordinatesToSeries e ambient v := by
  apply PowerSeries.ext
  intro k
  rw [coeff_coordinatesToSeries]
  cases k with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul]
    have coeffZero : (fun j => PowerSeries.coeff 0 (((PowerSeries.X (R := K)) • v) j)) = 0 := by
      funext j
      exact PowerSeries.coeff_zero_X_mul (v j)
    rw [coeffZero, map_zero, map_zero]
  | succ k =>
    have coeffNext : (fun j => PowerSeries.coeff (k + 1) (((PowerSeries.X (R := K)) • v) j)) =
        fun j => PowerSeries.coeff k (v j) := by
      funext j
      change PowerSeries.coeff (k + 1) (PowerSeries.X * v j) = _
      simpa only [pow_one] using PowerSeries.coeff_X_pow_mul (v j) 1 k
    rw [coeffNext]
    have h := PowerSeries.coeff_X_pow_mul (coordinatesToSeries e ambient v) 1 k
    rw [pow_one, coeff_coordinatesToSeries] at h
    exact h.symm

private theorem coefficient_constant_matrix [Fintype κ] (B : Matrix ι κ K)
    (v : κ → PowerSeries K) (k : ℕ) :
    (fun j => PowerSeries.coeff k ((B.map PowerSeries.C *ᵥ v) j)) =
      B *ᵥ (fun j => PowerSeries.coeff k (v j)) := by
  funext j
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, PowerSeries.coeff_C_mul]

private theorem coordinatesToSeries_toMatrix [Fintype ι] [Fintype κ] [DecidableEq κ]
    (e : Basis ι K M) (f : Basis κ K N) (ambient : M →ₗ[K] A)
    (F : N →ₗ[K] M) (v : κ → PowerSeries K) :
    coordinatesToSeries e ambient ((LinearMap.toMatrix f e F).map PowerSeries.C *ᵥ v) =
      coordinatesToSeries f (ambient.comp F) v := by
  apply PowerSeries.ext
  intro k
  rw [coeff_coordinatesToSeries, coeff_coordinatesToSeries, coefficient_constant_matrix]
  let w := f.equivFun.symm (fun j => PowerSeries.coeff k (v j))
  have coords : (f.repr w : κ → K) = fun j => PowerSeries.coeff k (v j) :=
    f.equivFun.apply_symm_apply _
  rw [← coords, LinearMap.toMatrix_mulVec_repr f e]
  change ambient (e.equivFun.symm (e.equivFun (F w))) =
    ambient (F (f.equivFun.symm (f.equivFun w)))
  rw [e.equivFun.symm_apply_apply, f.equivFun.symm_apply_apply]

variable [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Matrix of multiplication on the ambient algebra. -/
def multiplicationMatrix (e : Basis ι K A) (P : A) : Matrix ι ι K :=
  LinearMap.toMatrix e e (LinearMap.mulLeft K P)

/-- The fixed source basis is included into the ambient algebra before
applying multiplication by the pencil power. -/
def gradedPencilMatrix {R : Submodule K A} (e : Basis ι K A) (f : Basis κ K R)
    (P X : A) (t : ℕ) : Matrix ι κ K[X] :=
  restrictedPencil (multiplicationMatrix e P) (multiplicationMatrix e X)
    (LinearMap.toMatrix f e R.subtype) t

/-- Expand a regular rational matrix section and interpret its coefficients
in the fixed original degree subspace. -/
def regularExpansion {R : Submodule K A} {e : Basis ι K A} {f : Basis κ K R}
    {P X : A} {t : ℕ} {v0 : κ → K}
    (S : RegularKernelSection (gradedPencilMatrix e f P X t) v0) : PowerSeries A :=
  coordinatesToSeries f R.subtype S.series

/-- All Taylor coefficients of the actual regular rational certificates,
viewed in the ambient algebra. -/
def regularTaylorSpan {R : Submodule K A} (e : Basis ι K A) (f : Basis κ K R)
    (P X : A) (t : ℕ) : Submodule K A :=
  Submodule.span K {x | ∃ (v0 : κ → K)
    (S : RegularKernelSection (gradedPencilMatrix e f P X t) v0) (b : ℕ),
      PowerSeries.coeff b (regularExpansion S) = x}

theorem regularTaylorSpan_le_source {R : Submodule K A} (e : Basis ι K A) (f : Basis κ K R)
    (P X : A) (t : ℕ) : regularTaylorSpan e f P X t ≤ R := by
  apply Submodule.span_le.mpr
  rintro x ⟨v0,S,b,rfl⟩
  rw [regularExpansion, coeff_coordinatesToSeries]
  exact (f.equivFun.symm fun j => PowerSeries.coeff b (S.series j)).property

private theorem multiplicationMatrix_pow (e : Basis ι K A) (P : A) (t : ℕ) :
    multiplicationMatrix e P ^ t = multiplicationMatrix e (P ^ t) := by
  induction t with
  | zero =>
    rw [pow_zero, pow_zero, multiplicationMatrix]
    have oneAct : LinearMap.mulLeft K (1 : A) = LinearMap.id := by
      apply LinearMap.ext
      intro x
      exact one_mul x
    rw [oneAct, LinearMap.toMatrix_id]
  | succ t ih =>
    rw [pow_succ, ih, pow_succ]
    change LinearMap.toMatrix e e (LinearMap.mulLeft K (P ^ t)) *
        LinearMap.toMatrix e e (LinearMap.mulLeft K P) =
      LinearMap.toMatrix e e (LinearMap.mulLeft K (P ^ t * P))
    rw [← LinearMap.toMatrix_comp]
    congr 1
    apply LinearMap.ext
    intro x
    exact (mul_assoc _ _ _).symm

theorem gradedPencilMatrix_at_zero {R : Submodule K A} (e : Basis ι K A) (f : Basis κ K R)
    (P X : A) (t : ℕ) :
    matrixCoeff (gradedPencilMatrix e f P X t) 0 =
      LinearMap.toMatrix f e ((LinearMap.mulLeft K (P ^ t)).comp R.subtype) := by
  rw [gradedPencilMatrix, restrictedPencil_at_zero, multiplicationMatrix_pow, multiplicationMatrix]
  exact (LinearMap.toMatrix_comp f e e (LinearMap.mulLeft K (P ^ t)) R.subtype).symm

private theorem coordinatesToSeries_mulLeft (e : Basis ι K A) (P : A) (v : ι → PowerSeries K) :
    coordinatesToSeries e LinearMap.id ((multiplicationMatrix e P).map PowerSeries.C *ᵥ v) =
      PowerSeries.C P * coordinatesToSeries e LinearMap.id v := by
  rw [multiplicationMatrix, coordinatesToSeries_toMatrix]
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_C_mul, coeff_coordinatesToSeries, coeff_coordinatesToSeries]
  rfl

private theorem coordinatesToSeries_pencil (e : Basis ι K A) (P X : A)
    (v : ι → PowerSeries K) :
    coordinatesToSeries e LinearMap.id
      ((linearPencil (multiplicationMatrix e P) (multiplicationMatrix e X)).map
        (Polynomial.coeToPowerSeries.ringHom : K[X] →+* PowerSeries K) *ᵥ v) =
      pencil P X * coordinatesToSeries e LinearMap.id v := by
  have shape :
      (linearPencil (multiplicationMatrix e P) (multiplicationMatrix e X)).map
        (Polynomial.coeToPowerSeries.ringHom : K[X] →+* PowerSeries K) =
      (multiplicationMatrix e P).map PowerSeries.C +
        (PowerSeries.X (R := K)) • (multiplicationMatrix e X).map PowerSeries.C := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, linearPencil, map_add, map_mul, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, Polynomial.coe_X, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [shape, Matrix.add_mulVec, Matrix.smul_mulVec, coordinatesToSeries_add,
    coordinatesToSeries_X_smul, coordinatesToSeries_mulLeft, coordinatesToSeries_mulLeft,
    pencil, add_mul, mul_assoc]

private theorem coordinatesToSeries_pencil_power (e : Basis ι K A) (P X : A) (t : ℕ)
    (v : ι → PowerSeries K) :
    coordinatesToSeries e LinearMap.id
      ((linearPencil (multiplicationMatrix e P) (multiplicationMatrix e X) ^ t).map
        (Polynomial.coeToPowerSeries.ringHom : K[X] →+* PowerSeries K) *ᵥ v) =
      pencil P X ^ t * coordinatesToSeries e LinearMap.id v := by
  let Q := Polynomial.coeToPowerSeries.ringHom (R := K)
  let L := linearPencil (multiplicationMatrix e P) (multiplicationMatrix e X)
  change coordinatesToSeries e LinearMap.id ((Q.mapMatrix (L ^ t)) *ᵥ v) =
    pencil P X ^ t * coordinatesToSeries e LinearMap.id v
  induction t with
  | zero => rw [pow_zero, map_one, Matrix.one_mulVec, pow_zero, one_mul]
  | succ t ih =>
    rw [pow_succ', map_mul, ← Matrix.mulVec_mulVec]
    change coordinatesToSeries e LinearMap.id
        (L.map Q *ᵥ (Q.mapMatrix (L ^ t) *ᵥ v)) =
      pencil P X ^ (t + 1) * coordinatesToSeries e LinearMap.id v
    rw [coordinatesToSeries_pencil, ih, pow_succ', mul_assoc]

/-- At the generic-rank base point, every original homogeneous kernel
value really has a section all of whose coefficients remain in the
original degree subspace. -/
theorem graded_regular_kernel_family_of_rank {R : Submodule K A} (e : Basis ι K A) (f : Basis κ K R)
    (P X : A) (t : ℕ)
    (rankGood : (fractionMatrix (gradedPencilMatrix e f P X t)).rank ≤
      (matrixCoeff (gradedPencilMatrix e f P X t) 0).rank) :
    ∀ w ∈ baseKernel K R P t, ∃ (v0 : κ → K)
      (S : RegularKernelSection (gradedPencilMatrix e f P X t) v0),
        IsGradedKernelSection K R P X t (regularExpansion S) ∧
          PowerSeries.coeff 0 (regularExpansion S) = w := by
  intro w hw
  let wR : R := ⟨w, hw.1⟩
  let A' := gradedPencilMatrix e f P X t
  let co := f.equivFun wR
  have represented : matrixCoeff A' 0 *ᵥ co = 0 := by
    rw [show A' = gradedPencilMatrix e f P X t from rfl, gradedPencilMatrix_at_zero]
    change LinearMap.toMatrix f e ((LinearMap.mulLeft K (P^t)).comp R.subtype) *ᵥ
      (f.repr wR : κ → K) = 0
    rw [LinearMap.toMatrix_mulVec_repr f e]
    change (e.repr (P ^ t * w) : ι → K) = 0
    have killed : P ^ t * w = 0 := LinearMap.mem_ker.mp hw.2
    rw [killed, map_zero, Finsupp.coe_zero]
  obtain ⟨S⟩ := exists_regular_kernel_section A' rankGood co represented
  let v := S.series
  have kernelMatrix : A'.map (Polynomial.coeToPowerSeries.ringHom : K[X] →+* PowerSeries K) *ᵥ v = 0 :=
    S.series_in_kernel
  have starting (j : κ) : PowerSeries.coeff 0 (v j) = co j := S.series_coeff_zero j
  let u := coordinatesToSeries f R.subtype v
  have familyKilled : pencil P X ^ t * u = 0 := by
    have zero := congrArg (coordinatesToSeries e LinearMap.id) kernelMatrix
    rw [coordinatesToSeries_zero] at zero
    change coordinatesToSeries e LinearMap.id
      ((gradedPencilMatrix e f P X t).map
        (Polynomial.coeToPowerSeries.ringHom : K[X] →+* PowerSeries K) *ᵥ v) = 0 at zero
    rw [gradedPencilMatrix, restrictedPencil, Matrix.map_mul, ← Matrix.mulVec_mulVec,
      coordinatesToSeries_pencil_power] at zero
    have includeMatrix :
        ((LinearMap.toMatrix f e R.subtype).map (Polynomial.C : K →+* K[X])).map
            (Polynomial.coeToPowerSeries.ringHom : K[X] →+* PowerSeries K) =
          (LinearMap.toMatrix f e R.subtype).map PowerSeries.C := by
      apply Matrix.ext
      intro k j
      exact Polynomial.coe_C (R := K) ((LinearMap.toMatrix f e R.subtype) k j)
    rw [includeMatrix, coordinatesToSeries_toMatrix] at zero
    exact zero
  refine ⟨co, S, ⟨familyKilled, ?_⟩, ?_⟩
  · intro j
    change PowerSeries.coeff j (coordinatesToSeries f R.subtype v) ∈ R
    rw [coeff_coordinatesToSeries]
    exact (f.equivFun.symm fun k => PowerSeries.coeff j (v k)).property
  · change PowerSeries.coeff 0 (coordinatesToSeries f R.subtype v) = w
    rw [coeff_coordinatesToSeries, show (fun j => PowerSeries.coeff 0 (v j)) = co from funext starting,
      show co = f.equivFun wR from rfl, f.equivFun.symm_apply_apply]
    rfl

/-- Formal graded coverage, forgetting only the origin of the rational
section after retaining its genuine expansion. -/
theorem graded_kernel_family_of_rank {R : Submodule K A} (e : Basis ι K A) (f : Basis κ K R)
    (P X : A) (t : ℕ)
    (rankGood : (fractionMatrix (gradedPencilMatrix e f P X t)).rank ≤
      (matrixCoeff (gradedPencilMatrix e f P X t) 0).rank) :
    ∀ w ∈ baseKernel K R P t, ∃ u : PowerSeries A,
      IsGradedKernelSection K R P X t u ∧ PowerSeries.coeff 0 u = w := by
  intro w hw
  obtain ⟨_, S, hS⟩ := graded_regular_kernel_family_of_rank e f P X t rankGood w hw
  exact ⟨regularExpansion S, hS⟩

/-- R401 §4's filtration dimension inequality for the actual
multiplication pencil, requiring only full generic rank at the base
point and nonzero signed binomial coefficients. -/
theorem filtered_piece_rank_sum_of_genericRank [FiniteDimensional K A]
    {R : Submodule K A} (e : Basis ι K A) (f : Basis κ K R)
    (P X : A) {t h : ℕ} (i : ℕ) (positive : 0 < t) (within : t ≤ h)
    (rankGood : (fractionMatrix (gradedPencilMatrix e f P X t)).rank ≤
      (matrixCoeff (gradedPencilMatrix e f P X t) 0).rank)
    (scalarGood : ∀ k < i+1, let b := h - t + 1 + k
      (-1 : K) ^ b * ((t - 1 + b).choose b : K) ≠ 0) :
    let Rt := (baseKernel K R P t).map (LinearMap.mulLeft K (P ^ (t - 1)))
    (∑ k ∈ Finset.range (i + 1),
      Module.finrank K (Rt.map (LinearMap.mulLeft K (X ^ (h - t + 1 + k))))) ≤
      Module.finrank K ((taylorSpan K R P X t).map (LinearMap.mulLeft K (P ^ h))) :=
  filtered_piece_rank_sum_le K R P X i positive within
    (graded_kernel_family_of_rank e f P X t rankGood) scalarGood

/-- The same filtration inequality with the actual span of expansions
of regular rational sections on the right, matching the manuscript's
choice of L. The comparison with the larger formal-series span is not
needed: all base kernel values already occur at order zero in this L. -/
theorem filtered_piece_rank_sum_regular_of_genericRank [FiniteDimensional K A]
    {R : Submodule K A} (e : Basis ι K A) (f : Basis κ K R)
    (P X : A) {t h : ℕ} (i : ℕ) (positive : 0 < t) (within : t ≤ h)
    (rankGood : (fractionMatrix (gradedPencilMatrix e f P X t)).rank ≤
      (matrixCoeff (gradedPencilMatrix e f P X t) 0).rank)
    (scalarGood : ∀ k < i+1, let b := h - t + 1 + k
      (-1 : K) ^ b * ((t - 1 + b).choose b : K) ≠ 0) :
    let Rt := (baseKernel K R P t).map (LinearMap.mulLeft K (P ^ (t - 1)))
    (∑ k ∈ Finset.range (i + 1),
      Module.finrank K (Rt.map (LinearMap.mulLeft K (X ^ (h - t + 1 + k))))) ≤
      Module.finrank K ((regularTaylorSpan e f P X t).map (LinearMap.mulLeft K (P ^ h))) := by
  let L := regularTaylorSpan e f P X t
  have L_le : L ≤ R := regularTaylorSpan_le_source e f P X t
  have sameKernel : baseKernel K L P t = baseKernel K R P t := by
    apply le_antisymm (inf_le_inf L_le le_rfl)
    intro w hw
    obtain ⟨v0, S, _, initial⟩ := graded_regular_kernel_family_of_rank e f P X t rankGood w hw
    exact ⟨Submodule.subset_span ⟨v0,S,0,initial⟩, hw.2⟩
  have coverageInsideL : ∀ w ∈ baseKernel K L P t, ∃ u : PowerSeries A,
      IsGradedKernelSection K L P X t u ∧ PowerSeries.coeff 0 u = w := by
    intro w hw
    rw [sameKernel] at hw
    obtain ⟨v0, S, hk, initial⟩ := graded_regular_kernel_family_of_rank e f P X t rankGood w hw
    refine ⟨regularExpansion S, ⟨hk.1, ?_⟩, initial⟩
    intro j
    exact Submodule.subset_span ⟨v0,S,j,rfl⟩
  have lowerBound := filtered_piece_rank_sum_le K L P X i positive within coverageInsideL scalarGood
  dsimp only at lowerBound ⊢
  rw [sameKernel] at lowerBound
  exact lowerBound.trans (Submodule.finrank_mono (Submodule.map_mono (taylorSpan_le_source K L P X t)))

end

end KiwiLean.R401.GradedPencil
