module

public import KiwiLean.R401.TaggedTraceShape

@[expose] public section

/-!
# R401 §5: exact tagged inverse form (11)

The ordinary coefficient pairing weights an exponent by the product
of its factorials. The trace support remains exactly the displayed
tagged monomials and pure powers under the manuscript's characteristic
condition. This gives the Hilbert entries via the actual apolar ideal.
-/

namespace KiwiLean.R401.TaggedApolarForm

open scoped BigOperators
open Module MvPolynomial ColexShadow Monomial ColexRealizationShadow
  TaggedApolarRank ApolarTrace ApolarMonomialMatrix TaggedTraceShape

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {K σ τ ω : Type*} [Field K] [Fintype σ] [Fintype τ] [Fintype ω]

def rawExponent {α : Type*} [Fintype α] (a : α → ℕ) : α →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm a

theorem rawExponent_degree {α : Type*} [Fintype α] (a : α → ℕ) :
    (rawExponent a).degree = ∑ x, a x := by
  rw [Finsupp.degree_eq_sum]
  rfl

def factorialWeight {α : Type*} [Fintype α] (a : α → ℕ) : K :=
  ∏ x, ((a x).factorial : K)

theorem factorial_cast_ne_zero_through {d : ℕ}
    (good : ∀ k, 0 < k → k ≤ d → (k : K) ≠ 0) {m : ℕ} (bound : m ≤ d) :
    (m.factorial : K) ≠ 0 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact mul_ne_zero (good _ (by omega) bound) (ih (by omega))

theorem factorialWeight_ne_zero {α : Type*} [Fintype α] {d : ℕ}
    (good : ∀ k, 0 < k → k ≤ d → (k : K) ≠ 0) (a : α → ℕ) (degree : (∑ x, a x)=d) :
    factorialWeight (K:=K) a ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro x hx
  apply factorial_cast_ne_zero_through good
  rw [← degree]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx

/-- The exact coefficient-one form: one fresh variable per tag and one
fresh pure power per padding slot. -/
def form (d : ℕ) (terms : τ → σ → ℕ) : MvPolynomial (Vars σ τ ω) K :=
  (∑ z, MvPolynomial.monomial (rawExponent (tagTarget terms z)) 1) +
    ∑ w, MvPolynomial.monomial (rawExponent (pureTarget d w)) 1

theorem tagTarget_degree {d : ℕ} (hd : 0<d) (terms : τ → σ → ℕ)
    (degree : ∀ z, (∑ x, terms z x)=d-1) (z : τ) :
    (∑ x, tagTarget (ω:=ω) terms z x)=d := by
  rw [tagTarget, sum_combine, degree, sum_indicator]
  simp only [Pi.zero_apply, Finset.sum_const_zero, add_zero]
  omega

theorem pureTarget_degree (d : ℕ) (w : ω) :
    (∑ x, pureTarget (σ:=σ) (τ:=τ) d w x) = d := by
  rw [pureTarget, sum_combine, sum_indicator]
  simp

theorem form_homogeneous {d : ℕ} (hd : 0<d) (terms : τ → σ → ℕ)
    (degree : ∀ z, (∑ x, terms z x)=d-1) :
    form (K:=K) (ω:=ω) d terms ∈ H (Vars σ τ ω) K d := by
  unfold form
  apply Submodule.add_mem
  · apply Submodule.sum_mem
    intro z _
    apply MvPolynomial.isHomogeneous_monomial
    rw [rawExponent_degree, tagTarget_degree hd terms degree]
  · apply Submodule.sum_mem
    intro w _
    apply MvPolynomial.isHomogeneous_monomial
    rw [rawExponent_degree, pureTarget_degree]

/-- The ordinary apolar top trace assigns each monomial its form
coefficient times its multi-index factorial. -/
def ordinaryTop {α : Type*} [Fintype α] (d : ℕ) (f : MvPolynomial α K) : H α K d →ₗ[K] K :=
  traceFromValues (fun a => f.coeff (exponentFinsupp a) * factorialWeight a.val)

private theorem monomial_coeff_times_factorial {α : Type*} [Fintype α] {d : ℕ}
    (a : Exponent α d) (b : α → ℕ) :
    (MvPolynomial.monomial (rawExponent b) (1:K)).coeff (exponentFinsupp a) *
      factorialWeight a.val = (by classical exact if a.val=b then factorialWeight b else 0) := by
  classical
  rw [MvPolynomial.coeff_monomial]
  have iffEq : rawExponent b = exponentFinsupp a ↔ a.val=b := by
    change Finsupp.equivFunOnFinite.symm b = Finsupp.equivFunOnFinite.symm a.val ↔ _
    rw [Finsupp.equivFunOnFinite.symm.injective.eq_iff, eq_comm]
  simp_rw [iffEq]
  by_cases equal : a.val=b
  · simp [equal]
  · simp [equal]

theorem ordinaryTop_form_eq {d : ℕ} (terms : τ → σ → ℕ) :
    ordinaryTop d (form (K:=K) (ω:=ω) d terms) =
      traceFromValues (d:=d) (traceValues terms
        (fun z => factorialWeight (tagTarget (ω:=ω) terms z))
        (fun w => factorialWeight (pureTarget (σ:=σ) (τ:=τ) d w))) := by
  classical
  unfold ordinaryTop
  congr 1
  funext a
  rw [form, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum,
    Finset.sum_mul, Finset.sum_mul]
  simp_rw [monomial_coeff_times_factorial]
  rfl

theorem form_apolar_degree {d r : ℕ} (within : r ≤ d) (hr : 0 < r) (hs : 0 < d-r)
    (good : ∀ k, 0 < k → k ≤ d → (k : K) ≠ 0)
    (terms : τ → σ → ℕ) (degree : ∀ z, (∑ x,terms z x)=d-1) :
    finrank K (InverseSystemQuotient.quotientPiece
      (apolarIdeal (ordinaryTop d (form (K:=K) (ω:=ω) d terms))) r) =
      Fintype.card (TaggedDivisor terms r)+Fintype.card (TaggedDivisor terms (d-r))+Fintype.card ω := by
  rw [ordinaryTop_form_eq]
  exact apolar_degree_eq_tagged_shadows within hr hs _ _ _
    (fun z => factorialWeight_ne_zero good _ (tagTarget_degree (by omega) terms degree z))
    (fun w => factorialWeight_ne_zero good _ (pureTarget_degree d w)) degree

open ColexShadow in
/-- The exact middle Hilbert formula of (11), for any colex prefix and
any number of appended pure powers. -/
theorem colex_form_middle_degree (v d i M r : ℕ) (hi : 0 < i) (ir : i ≤ r) (middle : r ≤ d-i)
    (good : ∀ k, 0 < k → k ≤ d → (k : K) ≠ 0) :
    finrank K (InverseSystemQuotient.quotientPiece (apolarIdeal (ordinaryTop d
      (form (K:=K) (ω:=ω) d (paddedTerms (initialPrefix v (d-i) M) (i-1))))) r) =
      (lowerShadowFinset r (initialPrefix v (d-i) M)).card +
      (lowerShadowFinset (d-r) (initialPrefix v (d-i) M)).card + Fintype.card ω := by
  rw [form_apolar_degree (by omega) (by omega) (by omega) good,
    taggedDivisor_padded_card middle _ (initialPrefix_lower _ _ _) _,
    taggedDivisor_padded_card (by omega : d-r ≤ d-i) _ (initialPrefix_lower _ _ _) _]
  intro z
  change (∑ x, (padLeast (Nat.le_add_right (d-i) (i-1)) z.val).exponent x)=_
  rw [sum_exponent]
  omega


private theorem shadow_own_degree {v D : ℕ} (A : Finset (Monomial v D))
    (lower : IsLowerSet (A : Set (Monomial v D))) : lowerShadowFinset D A = A := by
  ext p
  rw [mem_lowerShadowFinset, mem_lowerShadow_iff_padLeast_mem le_rfl lower]
  have equal : padLeast (le_rfl : D≤D) p = p := by
    apply Monomial.ext
    intro x
    exact factor_pad_below le_rfl p 0 _ x x.isLt
  rw [equal]
  rfl

/-- Literal lower-endpoint family (11): choose exactly n−M−b_i(M)
fresh pure powers. One actual polynomial realizes both displayed
homogeneous quotient dimensions, with no Macaulay or growth premise. -/
theorem colex_form_hilbert_pair (v d i j n M : ℕ) (hi : 0 < i) (before : i < j) (half : 2*j ≤ d)
    (good : ∀ k, 0 < k → k ≤ d → (k : K) ≠ 0)
    (fits : M ≤ Fintype.card (Monomial v (d-i)))
    (feasible : M+(lowerShadowFinset i (initialPrefix v (d-i) M)).card ≤ n) :
    let P := initialPrefix v (d-i) M
    let ω' := Fin (n-M-(lowerShadowFinset i P).card)
    let F : MvPolynomial (Vars (Fin (v+1)) P ω') K :=
      form d (paddedTerms P (i-1))
    let I := apolarIdeal (ordinaryTop d F)
    I.IsHomogeneous (H (Vars (Fin (v+1)) P ω') K) ∧
    finrank K (InverseSystemQuotient.quotientPiece I i)=n ∧
    finrank K (InverseSystemQuotient.quotientPiece I j)=
      (lowerShadowFinset j P).card+(lowerShadowFinset (d-j) P).card+(n-M-(lowerShadowFinset i P).card) := by
  intro P ω' F I
  refine ⟨apolarIdeal_homogeneous _,?_,?_⟩
  · have h := colex_form_middle_degree (K:=K) (ω:=ω') v d i M i hi le_rfl (by omega) good
    change finrank K (InverseSystemQuotient.quotientPiece I i) =
      (lowerShadowFinset i P).card+(lowerShadowFinset (d-i) P).card+Fintype.card ω' at h
    rw [shadow_own_degree P (initialPrefix_lower _ _ _), show P.card=M from card_initialPrefix fits] at h
    have feasible' : M + (lowerShadowFinset i P).card ≤ n := feasible
    have pureCard : Fintype.card ω' = n-M-(lowerShadowFinset i P).card :=
      Fintype.card_fin _
    rw [h, pureCard]
    omega
  · have h := colex_form_middle_degree (K:=K) (ω:=ω') v d i M j hi before.le (by omega) good
    simpa only [ω', Fintype.card_fin] using h

end

end KiwiLean.R401.TaggedApolarForm
