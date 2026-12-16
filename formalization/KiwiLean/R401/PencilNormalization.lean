module

public import KiwiLean.R401.PencilGain
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

/-!
# R401 §2: selecting a line with x₀ = 1

Extract coefficients of a vector-valued polynomial using scalar
evaluation and linear functionals on a quotient. This gives a
linear-algebra proof of polarization by taking the coefficient of
s in (x+s y)^r repeatedly. The final rank-one conclusion retains
the source's nonzero top pairing and one-dimensional top space.
-/

namespace KiwiLean.R401.PencilNormalization

open scoped BigOperators Pointwise
open Module Finset KernelSection PencilFiltration PencilHighDegrees GradedPencil PencilGain

noncomputable section

section PolynomialExtraction

variable {K M : Type*} [Field K] [Infinite K] [AddCommGroup M] [Module K M]

/-- If all scalar evaluations of a finite vector-valued polynomial lie
in a subspace, so do its coefficients. Test after quotienting by
the subspace and applying an arbitrary scalar linear functional. -/
theorem coefficients_mem_of_evaluations_mem (W : Submodule K M) (I : Finset ℕ) (c : ℕ → M)
    (values : ∀ s : K, (∑ j ∈ I, s ^ j • c j) ∈ W) {k : ℕ} (hk : k ∈ I) :
    c k ∈ W := by
  apply (Submodule.Quotient.mk_eq_zero W).mp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro φ
  let q := ∑ j ∈ I, Polynomial.monomial j (φ (W.mkQ (c j)))
  have vanishes (s : K) : q.eval s = 0 := by
    have zero := (Submodule.Quotient.mk_eq_zero W).mpr (values s)
    have scalarZero : φ (W.mkQ (∑ j ∈ I, s ^ j • c j)) = 0 := by
      rw [W.mkQ_apply, zero, map_zero]
    simp only [map_sum, map_smul, smul_eq_mul] at scalarZero
    change (Polynomial.evalRingHom s) (∑ j ∈ I, Polynomial.monomial j (φ (W.mkQ (c j)))) = 0
    rw [map_sum]
    change (∑ j ∈ I, (Polynomial.monomial j (φ (W.mkQ (c j)))).eval s) = 0
    simp only [Polynomial.eval_monomial]
    have reordered : (∑ j ∈ I, φ (W.mkQ (c j)) * s ^ j) =
        ∑ j ∈ I, s ^ j * φ (W.mkQ (c j)) :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [reordered]
    exact scalarZero
  have zeroPolynomial : q = 0 := Polynomial.zero_of_eval_zero q vanishes
  have chosen : q.coeff k = φ (W.mkQ (c k)) := by
    rw [show q = ∑ j ∈ I, Polynomial.monomial j (φ (W.mkQ (c j))) from rfl,
      Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · exact Polynomial.coeff_monomial_same _ _
    · intro j _ ne
      exact Polynomial.coeff_monomial_of_ne _ ne.symm
    · intro absent
      exact (absent hk).elim
  change φ (W.mkQ (c k)) = 0
  rw [← chosen, zeroPolynomial, Polynomial.coeff_zero]

end PolynomialExtraction

section Polarization

variable (K : Type*) {A : Type*} [Field K] [Infinite K] [CommRing A] [Algebra K A]

/-- Extracting the first coefficient of (x+s y)^r successively replaces
the diagonal factors by arbitrary factors from the same subspace. -/
theorem pow_le_of_pure_powers_mem (V W : Submodule K A) (m : ℕ)
    (castNonzero : ∀ r, 0 < r → r ≤ m → (r : K) ≠ 0)
    (pure : ∀ x ∈ V, x ^ m ∈ W) : V ^ m ≤ W := by
  have mixed (k : ℕ) (hkm : k ≤ m) :
      ∀ z ∈ ((V : Set A) ^ k), ∀ x ∈ V, z * x ^ (m-k) ∈ W := by
    induction k with
    | zero =>
      intro z hz x hx
      have hz' : z = 1 := by simpa using hz
      rw [hz', Nat.sub_zero, one_mul]
      exact pure x hx
    | succ k ih =>
      intro z hz x hx
      rw [pow_succ] at hz
      obtain ⟨z₀, hz₀, y, hy, rfl⟩ := Set.mem_mul.mp hz
      let r := m-k
      have rPositive : 0 < r := by dsimp [r]; omega
      have castR : (r : K) ≠ 0 := castNonzero r rPositive (by dsimp [r]; omega)
      let c := fun j => (r.choose j : K) • (z₀ * x ^ (r-j) * y ^ j)
      have sampled (s : K) : (∑ j ∈ Finset.range (r+1), s ^ j • c j) ∈ W := by
        have xs := ih (Nat.le_of_succ_le hkm) z₀ hz₀ (x+s • y)
          (V.add_mem hx (V.smul_mem s hy))
        have expansion : (∑ j ∈ Finset.range (r+1), s ^ j • c j) =
            z₀ * (x + s • y) ^ r := by
          rw [add_comm x, add_pow, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          simp only [c, Algebra.smul_def, map_pow, map_natCast, mul_pow]
          ring
        rw [expansion]
        exact xs
      have coeffOne := coefficients_mem_of_evaluations_mem W (Finset.range (r+1)) c sampled
        (k := 1) (Finset.mem_range.mpr (by omega))
      change (r.choose 1 : K) • (z₀ * x ^ (r-1) * y ^ 1) ∈ W at coeffOne
      rw [Nat.choose_one_right, pow_one] at coeffOne
      have divided := W.smul_mem (r : K)⁻¹ coeffOne
      rw [smul_smul, inv_mul_cancel₀ castR, one_smul] at divided
      rw [show m-(k+1) = r-1 by dsimp [r]; omega]
      convert divided using 1
      ring
  rw [Submodule.pow_eq_span_pow_set]
  apply Submodule.span_le.mpr
  intro z hz
  have h := mixed m le_rfl z hz 0 (V.zero_mem)
  change z ∈ W
  rw [Nat.sub_self, pow_zero, mul_one] at h
  exact h

/-- The actual polarization statement: V^m is spanned by pure powers,
with explicit field-size and characteristic requirements. -/
theorem pure_powers_span (V : Submodule K A) (m : ℕ)
    (castNonzero : ∀ r, 0 < r → r ≤ m → (r : K) ≠ 0) :
    Submodule.span K {y | ∃ x ∈ V, x ^ m = y} = V ^ m := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro y ⟨x,hx,rfl⟩
    exact Submodule.pow_mem_pow V hx m
  · exact pow_le_of_pure_powers_mem K V _ m castNonzero fun x hx =>
      Submodule.subset_span ⟨x,hx,rfl⟩

/-- If the whole degree-m product is nonzero, at least one pure
power of a vector from V gives a nonzero product. -/
theorem exists_pure_power_product_ne_zero (U V : Submodule K A) (m : ℕ)
    (castNonzero : ∀ r, 0 < r → r ≤ m → (r : K) ≠ 0)
    (nonzeroProduct : U * V ^ m ≠ ⊥) :
    ∃ X ∈ V, ∃ u ∈ U, X ^ m * u ≠ 0 := by
  by_contra! allPureKill
  apply nonzeroProduct
  apply le_antisymm ?_ bot_le
  apply Submodule.mul_le.mpr
  intro u hu z hz
  have allKill : V ^ m ≤ LinearMap.ker (LinearMap.mulLeft K u) := by
    apply pow_le_of_pure_powers_mem K V _ m castNonzero
    intro X hX
    apply LinearMap.mem_ker.mpr
    change u * X ^ m = 0
    rw [mul_comm u]
    exact allPureKill X hX u hu
  apply (Submodule.mem_bot K).mpr
  exact LinearMap.mem_ker.mp (allKill hz)

/-- Given a nonzero top pairing and one-dimensional top space, choose X
so that the original piecewise profile satisfies exactly x_0 = 1. -/
theorem exists_normalized_certificateCounts [FiniteDimensional K A]
    (R V socle : Submodule K A) (P : A) (t m D : ℕ) (mPositive : 0 < m)
    (castNonzero : ∀ r, 0 < r → r ≤ m → (r : K) ≠ 0)
    (topPairing : residualImage K R P t * V ^ m ≠ ⊥)
    (topContained : residualImage K R P t * V ^ m ≤ socle)
    (socleDimension : finrank K socle = 1) :
    ∃ X ∈ V, certificateCounts K R P X t m D 0 = 1 := by
  let U := residualImage K R P t
  obtain ⟨X, hX, u, hu, nonzero⟩ := exists_pure_power_product_ne_zero K U V m castNonzero topPairing
  let piece := U.map (LinearMap.mulLeft K (X ^ m))
  have contained : piece ≤ socle := by
    rintro z ⟨w,hw,rfl⟩
    apply topContained
    change X ^ m * w ∈ U * V ^ m
    rw [mul_comm (X ^ m) w]
    exact Submodule.mul_mem_mul hw (Submodule.pow_mem_pow V hX m)
  have upper : finrank K piece ≤ 1 :=
    (Submodule.finrank_mono contained).trans (le_of_eq socleDimension)
  have lower : 1 ≤ finrank K piece := by
    apply Submodule.one_le_finrank_iff.mpr
    intro zero
    have witness : X ^ m * u ∈ piece := ⟨u,hu,rfl⟩
    rw [zero] at witness
    exact nonzero ((Submodule.mem_bot K).mp witness)
  refine ⟨X,hX,?_⟩
  rw [certificateCounts, ite_eq_left mPositive, Nat.sub_zero]
  exact le_antisymm upper lower

end Polarization

section NonzeroFromDrop

variable (K : Type*) {A ι κ : Type*} [Field K] [CommRing A] [Algebra K A]

private theorem residual_transport_to (R V : Submodule K A) (P : A) {a t : ℕ}
    (aPositive : 0 < a)
    (transport : ∀ j, 0 < j → j < t →
      V * residualImage K R P j ≤ residualImage K R P (j + 1)) :
    ∀ b, a+b ≤ t → residualImage K R P a * V^b ≤ residualImage K R P (a+b) := by
  intro b
  induction b with
  | zero => intro _; simp
  | succ b ih =>
    intro bound
    rw [pow_succ, ← mul_assoc, ← Nat.add_assoc]
    apply Submodule.mul_le.mpr
    intro x hx y hy
    rw [mul_comm x y]
    exact Submodule.mul_le.mp (transport (a+b) (by omega) (by omega))
      y hy x (ih (by omega) hx)

/-- A genuine drop forces R_t nonzero. If it were zero, transport
would kill every preceding residual space after multiplying by the
missing degree-one factors; perfect top separation rules this out.
Rank–nullity would then make P^t injective into the smaller target. -/
theorem residual_nonzero_from_drop [FiniteDimensional K A]
    (R V J : Submodule K A) (P : A) {t D : ℕ} (_positive : 0 < t) (within : t ≤ D+1)
    (targetContains : R.map (LinearMap.mulLeft K (P^t)) ≤ J)
    (drop : finrank K J < finrank K R)
    (transport : ∀ a, 0 < a → a < t →
      V * residualImage K R P a ≤ residualImage K R P (a + 1))
    (topSeparates : ∀ a ∈ Finset.Icc 1 t, ∀ u ∈ residualImage K R P a,
      u ≠ 0 → ∃ z ∈ V ^ (D+1-a), u*z ≠ 0) :
    residualImage K R P t ≠ ⊥ := by
  intro zeroT
  have allZero : ∀ a ∈ Finset.Icc 1 t, residualImage K R P a = ⊥ := by
    intro a ha
    have aBounds := Finset.mem_Icc.mp ha
    have firstKill := residual_transport_to K R V P (a := a) (t := t) (by omega)
      transport (t-a) (by omega)
    rw [show a+(t-a)=t by omega, zeroT] at firstKill
    have longKill : residualImage K R P a * V ^ (D+1-a) ≤ ⊥ := by
      rw [show D+1-a=(t-a)+(D+1-t) by omega, pow_add, ← mul_assoc]
      apply Submodule.mul_le.mpr
      intro x hx z _
      have zero : x = 0 := (Submodule.mem_bot K).mp (firstKill hx)
      rw [zero, zero_mul]
      exact Submodule.zero_mem _
    apply le_antisymm ?_ bot_le
    intro u hu
    apply (Submodule.mem_bot K).mpr
    by_contra ne
    obtain ⟨z,hz,nonzero⟩ := topSeparates a ha u hu ne
    exact nonzero ((Submodule.mem_bot K).mp (longKill (Submodule.mul_mem_mul hu hz)))
  have zeroKernel : finrank K (baseKernel K R P t) = 0 := by
    rw [baseKernel_finrank_eq_sum_residualImages K R P t]
    apply Finset.sum_eq_zero
    intro a ha
    rw [allZero a ha, finrank_bot]
  have total := powerImage_add_kernel_dimension K R P t
  have bound := Submodule.finrank_mono targetContains
  omega

/-- Exact source normalization: the positive drop, the regular-pencil
transport for the earlier orders, and perfect top separation supply
the nonzero top pairing needed for polarization. -/
theorem exists_normalized_certificateCounts_from_drop [Infinite K] [FiniteDimensional K A]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {R : Submodule K A} (e : Basis ι K A) (f : Basis κ K R)
    (V J socle : Submodule K A) (P : A) {t m D : ℕ}
    (positive : 0 < t) (mPositive : 0 < m) (degree : D + 1 = m+t)
    (targetContains : R.map (LinearMap.mulLeft K (P^t)) ≤ J)
    (drop : finrank K J < finrank K R)
    (rankEarly : ∀ a, 0 < a → a < t → ∀ Y ∈ V,
      (fractionMatrix (gradedPencilMatrix e f P Y a)).rank ≤
        (matrixCoeff (gradedPencilMatrix e f P Y a) 0).rank)
    (scalarEarly : ∀ a, 0 < a → a < t → (a : K) ≠ 0)
    (castNonzero : ∀ r, 0 < r → r ≤ m → (r : K) ≠ 0)
    (topSeparates : ∀ a ∈ Finset.Icc 1 t, ∀ u ∈ residualImage K R P a,
      u ≠ 0 → ∃ z ∈ V ^ (D+1-a), u*z ≠ 0)
    (topContained : residualImage K R P t * V ^ m ≤ socle)
    (socleDimension : finrank K socle = 1) :
    ∃ X ∈ V, certificateCounts K R P X t m D 0 = 1 := by
  have transport (a : ℕ) (ha : 0 < a) (before : a < t) :
      V * residualImage K R P a ≤ residualImage K R P (a+1) :=
    residualImage_mul_le_next_of_genericRank K e f V P ha
      (scalarEarly a ha before) (rankEarly a ha before)
  have nonzero := residual_nonzero_from_drop K R V J P positive (by omega : t ≤ D+1)
    targetContains drop transport topSeparates
  have topNonzero : residualImage K R P t * V^m ≠ ⊥ := by
    intro zero
    apply nonzero
    apply le_antisymm ?_ bot_le
    intro u hu
    apply (Submodule.mem_bot K).mpr
    by_contra nu
    obtain ⟨z,hz,nz⟩ := topSeparates t (Finset.mem_Icc.mpr ⟨positive, le_rfl⟩) u hu nu
    rw [show D+1-t=m by omega] at hz
    have hzProd := Submodule.mul_mem_mul hu hz
    rw [zero] at hzProd
    exact nz ((Submodule.mem_bot K).mp hzProd)
  exact exists_normalized_certificateCounts K R V socle P t m D mPositive castNonzero
    topNonzero topContained socleDimension

end NonzeroFromDrop

section GenericSelection

variable {K σ ι : Type*} [Field K] [Infinite K]

/-- Over an infinite field finitely many nonzero homogeneous polynomial
conditions hold at one point. For the manuscript they can be picked
from pivot minors and the nonzero top contraction polynomial. -/
theorem exists_simultaneous_nonzero_homogeneous (I : Finset ι)
    (p : ι → MvPolynomial σ K) (degree : ι → ℕ)
    (homogeneous : ∀ j ∈ I, (p j).IsHomogeneous (degree j))
    (nonzero : ∀ j ∈ I, p j ≠ 0) :
    ∃ v : σ → K, ∀ j ∈ I, MvPolynomial.eval v (p j) ≠ 0 := by
  let q := ∏ j ∈ I, p j
  have qHomogeneous : q.IsHomogeneous (∑ j ∈ I, degree j) :=
    MvPolynomial.IsHomogeneous.prod I p degree homogeneous
  have qNonzero : q ≠ 0 := Finset.prod_ne_zero_iff.mpr nonzero
  have existsV : ∃ v : σ → K, MvPolynomial.eval v q ≠ 0 := by
    by_contra! h
    exact qNonzero (qHomogeneous.eq_zero_of_forall_eval_eq_zero h)
  obtain ⟨v,hv⟩ := existsV
  refine ⟨v,?_⟩
  change MvPolynomial.eval v (∏ j ∈ I, p j) ≠ 0 at hv
  rw [map_prod] at hv
  exact Finset.prod_ne_zero_iff.mp hv

end GenericSelection

end

end KiwiLean.R401.PencilNormalization
