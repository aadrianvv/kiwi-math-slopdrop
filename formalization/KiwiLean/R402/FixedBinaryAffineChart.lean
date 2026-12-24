module

public import KiwiLean.R402.FixedSurfaceLineQuotient

@[expose] public section

/-!
# R402 §5: choose a true affine coordinate at the selected binary line

A nonzero binary equation has a finite point off its divisor. Send that
point to infinity by a degree-preserving invertible linear change.
The resulting dehomogenization has full degree, because its leading
coefficient is the value at infinity. Rescaling by that nonzero
coefficient gives the monic equation without changing its ideal.
-/

set_option autoImplicit false

namespace KiwiLean.R402.FixedBinaryAffineChart

open MvPolynomial Finset
open FixedSurfaceLineTrace FixedSurfaceLineQuotient
open R401.ApolarTrace R401.ApolarAlgebra
open scoped Polynomial BigOperators

noncomputable section

variable {K : Type*} [Field K]

/-- New coordinates [U:V] correspond to [V:U+cV] in the original line. -/
def changeBinaryForward (c : K) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![X 1, X 0 + C c * X 1]

def changeBinaryBackward (c : K) : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K :=
  aeval ![X 1 - C c * X 0, X 0]

theorem binary_forward_backward (c : K) :
    (changeBinaryForward c).comp (changeBinaryBackward c) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [changeBinaryForward, changeBinaryBackward]

theorem binary_backward_forward (c : K) :
    (changeBinaryBackward c).comp (changeBinaryForward c) = AlgHom.id K _ := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [changeBinaryForward, changeBinaryBackward]

def changeBinary (c : K) : MvPolynomial (Fin 2) K ≃ₐ[K] MvPolynomial (Fin 2) K :=
  AlgEquiv.ofAlgHom (changeBinaryForward c) (changeBinaryBackward c)
    (binary_forward_backward c) (binary_backward_forward c)

theorem changeBinary_linear (c : K) (i : Fin 2) :
    ((![X 1, X 0 + C c * X 1] : Fin 2 → MvPolynomial (Fin 2) K) i).IsHomogeneous 1 := by
  fin_cases i
  · exact isHomogeneous_X K 1
  · have prod : (C c * X 1 : MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
      (isHomogeneous_C (Fin 2) c).mul (isHomogeneous_X K 1)
    exact (isHomogeneous_X K 0).add prod

theorem changeBinary_symm_linear (c : K) (i : Fin 2) :
    ((![X 1 - C c * X 0, X 0] : Fin 2 → MvPolynomial (Fin 2) K) i).IsHomogeneous 1 := by
  fin_cases i
  · have prod : (C c * X 0 : MvPolynomial (Fin 2) K).IsHomogeneous 1 :=
      (isHomogeneous_C (Fin 2) c).mul (isHomogeneous_X K 0)
    exact (isHomogeneous_X K 1).sub prod
  · exact isHomogeneous_X K 0

theorem changeBinary_grade (c : K) {r : ℕ} {F : MvPolynomial (Fin 2) K}
    (grading : F.IsHomogeneous r) : (changeBinary c F).IsHomogeneous r := by
  simpa only [changeBinary, AlgEquiv.ofAlgHom_apply, changeBinaryForward, one_mul] using
    grading.aeval _ (changeBinary_linear c)

theorem changeBinary_symm_grade (c : K) {r : ℕ} {F : MvPolynomial (Fin 2) K}
    (grading : F.IsHomogeneous r) : ((changeBinary c).symm F).IsHomogeneous r := by
  change ((changeBinaryBackward c) F).IsHomogeneous r
  simpa only [changeBinaryBackward, one_mul] using grading.aeval _ (changeBinary_symm_linear c)

def changeBinaryDegree (c : K) (r : ℕ) : H (Fin 2) K r ≃ₗ[K] H (Fin 2) K r where
  toFun F := ⟨changeBinary c F.val, changeBinary_grade c F.property⟩
  invFun F := ⟨(changeBinary c).symm F.val, changeBinary_symm_grade c F.property⟩
  left_inv F := Subtype.ext ((changeBinary c).symm_apply_apply F.val)
  right_inv F := Subtype.ext ((changeBinary c).apply_symm_apply F.val)
  map_add' F G := Subtype.ext (map_add (changeBinary c) F.val G.val)
  map_smul' a F := Subtype.ext (map_smul (changeBinary c) a F.val)

theorem dehom_eval (F : MvPolynomial (Fin 2) K) (c : K) :
    (dehom F).eval c = MvPolynomial.eval ![1, c] F := by
  have comp : (Polynomial.aeval c).comp (dehom (K := K)) = MvPolynomial.aeval ![1, c] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [dehom]
  simpa only [AlgHom.comp_apply, Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id,
    aeval_eq_eval] using DFunLike.congr_fun comp F

theorem changeBinary_eval_infinity (c : K) (F : MvPolynomial (Fin 2) K) :
    MvPolynomial.eval ![0, 1] (changeBinary c F) = MvPolynomial.eval ![1, c] F := by
  have comp : (MvPolynomial.aeval (![0, 1] : Fin 2 → K)).comp (changeBinaryForward c) =
      MvPolynomial.aeval ![1, c] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [changeBinaryForward]
  simpa only [AlgHom.comp_apply, changeBinary, AlgEquiv.ofAlgHom_apply, aeval_eq_eval] using
    DFunLike.congr_fun comp F

private theorem eval_homogenize_top (p : K[X]) (b : ℕ) :
    MvPolynomial.eval ![1, 0] (p.homogenize b) = p.coeff b := by
  classical
  rw [Polynomial.homogenize, map_sum, Finset.sum_eq_single (b, 0)]
  · rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp
  · intro kl hkl different
    rw [mem_antidiagonal] at hkl
    have positive : kl.2 ≠ 0 := by
      intro zero
      apply different
      exact Prod.ext (by omega) zero
    rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
    simp [zero_pow positive]
  · intro no
    exact (no (mem_antidiagonal.mpr (by simp))).elim

/-- The coefficient of t^b in the affine read is exactly evaluation at infinity. -/
theorem dehom_coeff_infinity {b : ℕ} (P : H (Fin 2) K b) :
    (dehom P.val).coeff b = MvPolynomial.eval ![0, 1] P.val := by
  have restored := congrArg (MvPolynomial.eval (![0, 1] : Fin 2 → K)) (homogeneousLift_dehom P)
  change MvPolynomial.eval ![0, 1] (rename swapVariables ((dehom P.val).homogenize b)) =
    MvPolynomial.eval ![0, 1] P.val at restored
  have switched : (![0, 1] : Fin 2 → K) ∘ swapVariables = ![1, 0] := by
    funext i
    fin_cases i <;> rfl
  rw [eval_rename, switched, eval_homogenize_top] at restored
  exact restored

/-- Choose the new point at infinity away from the nonzero equation.
The proof does not require split roots or an uncountable field. -/
theorem exists_full_degree_chart [Infinite K] {b : ℕ} (P : H (Fin 2) K b) (P_ne : P.val ≠ 0) :
    ∃ c : K, (dehom ((changeBinaryDegree c b) P).val).natDegree = b ∧
      (dehom ((changeBinaryDegree c b) P).val).leadingCoeff ≠ 0 := by
  have old_ne : dehom P.val ≠ 0 := by
    intro zero
    apply P_ne
    have P_zero : P = 0 := dehom_injective_grade b (by
      change dehom P.val = dehom (0 : MvPolynomial (Fin 2) K)
      rw [zero, map_zero])
    exact congrArg Subtype.val P_zero
  have point := show ∃ c : K, (dehom P.val).eval c ≠ 0 from by
    by_contra! none
    exact old_ne (Polynomial.zero_of_eval_zero _ none)
  obtain ⟨c, good⟩ := point
  let moved := changeBinaryDegree c b P
  have readTop : (dehom moved.val).coeff b ≠ 0 := by
    rw [dehom_coeff_infinity]
    change MvPolynomial.eval ![0, 1] (changeBinary c P.val) ≠ 0
    rwa [changeBinary_eval_infinity, ← dehom_eval]
  have full := le_antisymm (dehom_degree_le_grade moved) (Polynomial.le_natDegree_of_ne_zero readTop)
  exact ⟨c, full, by rwa [← Polynomial.coeff_natDegree, full]⟩

/-- Transport the original binary functional through the same exact
degree-preserving algebra equivalence. -/
def movedTrace (c : K) {k : ℕ} (G : H (Fin 2) K k →ₗ[K] K) : H (Fin 2) K k →ₗ[K] K :=
  G.comp (changeBinaryDegree c k).symm.toLinearMap

/-- The rotation transports the actual homogeneous apolar relation
rather than just the dimension of its degree piece. -/
theorem movedTrace_apolar_iff (c : K) {k r : ℕ} (G : H (Fin 2) K k →ₗ[K] K)
    (within : r ≤ k) (F : H (Fin 2) K r) :
    ((changeBinaryDegree c r) F).val ∈ apolarIdeal (movedTrace c G) ↔ F.val ∈ apolarIdeal G := by
  have moved_product (Q : H (Fin 2) K (k - r)) :
      extendTop (movedTrace c G) (((changeBinaryDegree c r) F).val *
        ((changeBinaryDegree c (k - r)) Q).val) = extendTop G (F.val * Q.val) := by
    let product : H (Fin 2) K k := ⟨F.val * Q.val, by
      have h := (show F.val.IsHomogeneous r from F.property).mul Q.property
      rwa [Nat.add_sub_of_le within] at h⟩
    have same : ((changeBinaryDegree c k) product).val =
        ((changeBinaryDegree c r) F).val * ((changeBinaryDegree c (k - r)) Q).val := by
      change changeBinary c (F.val * Q.val) = _
      exact map_mul _ _ _
    rw [← same, extendTop_at_top]
    change G ((changeBinaryDegree c k).symm ((changeBinaryDegree c k) product)) =
      extendTop G product.val
    rw [LinearEquiv.symm_apply_apply, extendTop_at_top]
  rw [apolar_mem_iff_complement (movedTrace c G) ((changeBinaryDegree c r) F).property,
    apolar_mem_iff_complement G F.property]
  constructor
  · intro all Q
    rw [← moved_product]
    exact all _
  · intro all W
    obtain ⟨Q, rfl⟩ := (changeBinaryDegree c (k - r)).surjective W
    rw [moved_product]
    exact all Q

/-- Normalize only the chosen binary representative, not the original
ambient hypersurface or its previously chosen rank spaces. -/
def monicBinary {b : ℕ} (P : H (Fin 2) K b) : H (Fin 2) K b :=
  (dehom P.val).leadingCoeff⁻¹ • P

theorem dehom_monicBinary {b : ℕ} (P : H (Fin 2) K b) :
    dehom (monicBinary P).val =
      Polynomial.C (dehom P.val).leadingCoeff⁻¹ * dehom P.val := by
  change dehom ((dehom P.val).leadingCoeff⁻¹ • P.val) = _
  rw [map_smul, Algebra.smul_def, Polynomial.algebraMap_eq]

theorem monicBinary_monic {b : ℕ} (P : H (Fin 2) K b) (lc : (dehom P.val).leadingCoeff ≠ 0) :
    (dehom (monicBinary P).val).Monic := by
  rw [dehom_monicBinary, Polynomial.Monic.def, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, inv_mul_cancel₀ lc]

theorem monicBinary_degree {b : ℕ} (P : H (Fin 2) K b)
    (lc : (dehom P.val).leadingCoeff ≠ 0) :
    (dehom (monicBinary P).val).natDegree = (dehom P.val).natDegree := by
  rw [dehom_monicBinary, Polynomial.natDegree_C_mul (inv_ne_zero lc)]

theorem monicBinary_span {b : ℕ} (P : H (Fin 2) K b) (lc : (dehom P.val).leadingCoeff ≠ 0) :
    Ideal.span {(monicBinary P).val} = Ideal.span {P.val} := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ rfl
    change (dehom P.val).leadingCoeff⁻¹ • P.val ∈ Ideal.span {P.val}
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton P.val))
  · apply Ideal.span_le.mpr
    rintro _ rfl
    have same : (dehom P.val).leadingCoeff • (monicBinary P).val = P.val := by
      change (dehom P.val).leadingCoeff • (dehom P.val).leadingCoeff⁻¹ • P.val = _
      rw [smul_smul, mul_inv_cancel₀ lc, one_smul]
    rw [← same, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton (monicBinary P).val))

/-- The quotient by the old binary equation is the quotient by its
rotated monic representative, on the actual linear coordinate map. -/
def monicBinaryEquiv {b : ℕ} (P : H (Fin 2) K b) (c : K)
    (lc : (dehom ((changeBinaryDegree c b) P).val).leadingCoeff ≠ 0) :
    (MvPolynomial (Fin 2) K ⧸ Ideal.span {P.val}) ≃ₐ[K]
      MvPolynomial (Fin 2) K ⧸ Ideal.span {(monicBinary ((changeBinaryDegree c b) P)).val} :=
  Ideal.quotientEquivAlg _ _ (changeBinary c) (by
    rw [monicBinary_span _ lc, Ideal.map_span, Set.image_singleton]
    rfl)

@[simp] theorem monicBinaryEquiv_mk {b : ℕ} (P : H (Fin 2) K b) (c : K)
    (lc : (dehom ((changeBinaryDegree c b) P).val).leadingCoeff ≠ 0) (F : MvPolynomial (Fin 2) K) :
    monicBinaryEquiv P c lc ((Ideal.Quotient.mkₐ K (Ideal.span {P.val})) F) =
      (Ideal.Quotient.mkₐ K (Ideal.span {(monicBinary ((changeBinaryDegree c b) P)).val}))
        (changeBinary c F) := rfl

theorem movedTrace_minimum (c : K) {k b : ℕ} (G : H (Fin 2) K k →ₗ[K] K) (within : b ≤ k)
    (minimal : ∀ {r : ℕ} (F : H (Fin 2) K r), r < b → F.val ∈ apolarIdeal G → F.val = 0)
    {r : ℕ} (M : H (Fin 2) K r) (small : r < b) (apolar : M.val ∈ apolarIdeal (movedTrace c G)) :
    M.val = 0 := by
  obtain ⟨F, rfl⟩ := (changeBinaryDegree c r).surjective M
  have original := (movedTrace_apolar_iff c G (by omega) F).mp apolar
  change changeBinary c F.val = 0
  rw [minimal F small original, map_zero]

@[simp] theorem changeBinary_old_U (c : K) :
    changeBinary c (X 0 : MvPolynomial (Fin 2) K) = X 1 := by
  change changeBinaryForward c (X 0) = _
  simp [changeBinaryForward]

@[simp] theorem changeBinary_old_V_minus_U (c : K) :
    changeBinary c (X 1 - C c * X 0 : MvPolynomial (Fin 2) K) = X 0 := by
  change changeBinaryForward c (X 1 - C c * X 0) = _
  simp [changeBinaryForward]

end

end KiwiLean.R402.FixedBinaryAffineChart
