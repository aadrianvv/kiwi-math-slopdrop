module

public import KiwiLean.R402.SquareZeroSpan
public import KiwiLean.R401.GenericRankOpen

@[expose] public section

/-!
# R402 §1: extending the square-zero calculation off a principal open

The reusable polynomial density and basis-coordinate algebra are made
explicit. One polynomial witnesses the good pair open set, including
any cleared denominators and the linear spanning condition. This
file does not assume that the concrete Grassmannian chart or rational
family has already been constructed.
-/

namespace KiwiLean.R402.PolynomialOpenSpan

open scoped BigOperators
open Module
open KiwiLean.R401.PencilNecessity KiwiLean.R401.GenericRankOpen
open KiwiLean.R402.SquareZeroSpan

noncomputable section

variable {K A ι σ : Type*} [Field K] [CommRing A] [Algebra K A]

/-- A polynomial vanishing wherever a nonzero polynomial is nonzero
vanishes identically over an infinite field. -/
theorem zero_of_vanish_on_principal_open [Infinite K]
    (p openPolynomial : MvPolynomial σ K) (openNonzero : openPolynomial ≠ 0)
    (vanish : ∀ x, MvPolynomial.eval x openPolynomial ≠ 0 → MvPolynomial.eval x p = 0) :
    p = 0 := by
  have productZero : p*openPolynomial=0 := by
    apply zero_of_all_evaluations
    intro x
    rw [map_mul]
    by_cases h : MvPolynomial.eval x openPolynomial = 0
    · rw [h,mul_zero]
    · rw [vanish x h,zero_mul]
  exact (mul_eq_zero.mp productZero).resolve_right openNonzero

variable [Fintype ι]

/-- Evaluate the polynomial numerator of the selected vector in its
fixed finite basis. -/
def evaluatedVector (e : Basis ι K A) (P : ι → MvPolynomial σ K) (x : σ → K) : A :=
  ∑ i, MvPolynomial.eval x (P i) • e i

/-- The k-th coordinate polynomial of the product of the two numerators;
the left and right affine variables are genuinely independent. -/
def pairCoordinate (e : Basis ι K A) (P : ι → MvPolynomial σ K) (k : ι) :
    MvPolynomial (σ ⊕ σ) K :=
  ∑ i, ∑ j, MvPolynomial.C (e.repr (e i*e j) k) *
    MvPolynomial.rename Sum.inl (P i) * MvPolynomial.rename Sum.inr (P j)

theorem eval_pairCoordinate (e : Basis ι K A) (P : ι → MvPolynomial σ K) (k : ι)
    (x : σ ⊕ σ → K) :
    MvPolynomial.eval x (pairCoordinate e P k) =
      e.repr (evaluatedVector e P (x ∘ Sum.inl) * evaluatedVector e P (x ∘ Sum.inr)) k := by
  classical
  simp only [pairCoordinate, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_rename,
    evaluatedVector]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul]
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Vanishing of products on the nonempty principal open implies
vanishing for all specialized products of the polynomial numerators. -/
theorem products_zero_of_principal_open [Infinite K] (e : Basis ι K A)
    (P : ι → MvPolynomial σ K) (openPolynomial : MvPolynomial (σ ⊕ σ) K)
    (openNonzero : openPolynomial ≠ 0)
    (vanish : ∀ x : σ ⊕ σ → K, MvPolynomial.eval x openPolynomial ≠ 0 →
      evaluatedVector e P (x ∘ Sum.inl) * evaluatedVector e P (x ∘ Sum.inr) = 0) :
    ∀ x y, evaluatedVector e P x * evaluatedVector e P y = 0 := by
  have coordinates (k : ι) : pairCoordinate e P k = 0 := by
    apply zero_of_vanish_on_principal_open _ openPolynomial openNonzero
    intro z hz
    rw [eval_pairCoordinate, vanish z hz, map_zero, Finsupp.zero_apply]
  intro x y
  apply e.repr.injective
  ext k
  have h := eval_pairCoordinate e P k (Sum.elim x y)
  rw [coordinates, map_zero] at h
  change 0 = e.repr (evaluatedVector e P x * evaluatedVector e P y) k at h
  rw [h.symm, map_zero, Finsupp.zero_apply]

/-- A cleared-rational selection is square-zero in span if the
pointwise product vanishes on the specified principal open. -/
theorem span_squareZero_of_principal_open [Infinite K] (e : Basis ι K A)
    (P : ι → MvPolynomial σ K) (openPolynomial : MvPolynomial (σ ⊕ σ) K)
    (openNonzero : openPolynomial ≠ 0)
    (selected : Set (σ → K)) (v : (σ → K) → A) (scale : (σ → K) → K)
    (rep : ∀ x ∈ selected, v x = scale x • evaluatedVector e P x)
    (vanish : ∀ x : σ ⊕ σ → K, MvPolynomial.eval x openPolynomial ≠ 0 →
      evaluatedVector e P (x ∘ Sum.inl) * evaluatedVector e P (x ∘ Sum.inr) = 0) :
    Submodule.span K (v '' selected) * Submodule.span K (v '' selected) = ⊥ := by
  apply span_mul_span_eq_bot
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [rep x hx, rep y hy, smul_mul_smul_comm,
    products_zero_of_principal_open e P openPolynomial openNonzero vanish, smul_zero]

/-- The exact R402 algebraic mechanism on a chart: each selected
vector is given up to a nonzero scalar on the good pair open;
the good pair's linear killers span degree one. No statement
about finding this particular chart or family is built into this result. -/
theorem span_squareZero_of_spanning_on_open [Infinite K] {d s : ℕ}
    (S : GradedSource K A d) (below : s+s < d)
    (e : Basis ι K A) (P : ι → MvPolynomial σ K)
    (openPolynomial : MvPolynomial (σ ⊕ σ) K) (openNonzero : openPolynomial ≠ 0)
    (selected : Set (σ → K)) (v : (σ → K) → A) (scale : (σ → K) → K)
    (rep : ∀ x ∈ selected, v x = scale x • evaluatedVector e P x)
    (degree : ∀ x ∈ selected, v x ∈ S.piece s)
    (goodPair : ∀ x : σ ⊕ σ → K, MvPolynomial.eval x openPolynomial ≠ 0 →
      x ∘ Sum.inl ∈ selected ∧ x ∘ Sum.inr ∈ selected ∧
        scale (x ∘ Sum.inl) ≠ 0 ∧ scale (x ∘ Sum.inr) ≠ 0 ∧
        S.piece 1 ≤ linearKillers S (v (x ∘ Sum.inl)) ⊔ linearKillers S (v (x ∘ Sum.inr))) :
    Submodule.span K (v '' selected) * Submodule.span K (v '' selected) = ⊥ := by
  apply span_squareZero_of_principal_open e P openPolynomial openNonzero selected v scale rep
  intro x hx
  obtain ⟨left,right,nonzeroL,nonzeroR,span⟩ := goodPair x hx
  have h := mul_eq_zero_of_spanning_killers S (degree _ left) (degree _ right) below span
  rw [rep _ left, rep _ right, smul_mul_smul_comm] at h
  exact (smul_eq_zero.mp h).resolve_left (mul_ne_zero nonzeroL nonzeroR)

end

end KiwiLean.R402.PolynomialOpenSpan
