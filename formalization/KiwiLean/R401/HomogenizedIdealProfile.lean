module

public import KiwiLean.R401.ProjectionSimultaneous

@[expose] public section

/-!
# R401 §7: a single tagged algebra for a finite monomial order ideal

Adding the homogenizing variable makes each retained exponent a term
of degree d−1. Its degree-r tagged divisors are precisely the
degree-r homogenizations of members of the original order ideal
of degree at most r. The checked tagged trace rank therefore decides
all Hilbert entries for one and the same actual algebra.
-/

namespace KiwiLean.R401.HomogenizedIdealProfile

open Module ColexRealizationShadow TaggedApolarRank TaggedApolarForm
open ApolarAlgebra ApolarTrace TaggedTraceShape PencilNecessity ProjectionSimultaneous
open scoped BigOperators

noncomputable section

variable {σ : Type} [Fintype σ]

/-- Total degree in the original, non-homogenizing variables. -/
def exponentDegree (a : σ → ℕ) : ℕ := ∑ x, a x

/-- The genuine finite degree filtration of the retained order ideal. -/
def lowTerms (A : Finset (σ → ℕ)) (r : ℕ) : Finset (σ → ℕ) :=
  A.filter (fun a => exponentDegree a ≤ r)

def DownwardClosed (A : Finset (σ → ℕ)) : Prop :=
  ∀ a ∈ A, ∀ b : σ → ℕ, (∀ x, b x ≤ a x) → b ∈ A

/-- The homogenizing variable is the extra `none` letter. -/
def homogeneousTerm (D : ℕ) (a : σ → ℕ) : Option σ → ℕ
  | none => D-exponentDegree a
  | some x => a x

theorem homogeneousTerm_degree (D : ℕ) (a : σ → ℕ) (fits : exponentDegree a ≤ D) :
    (∑ x, homogeneousTerm D a x) = D := by
  rw [Fintype.sum_option]
  change D-exponentDegree a + exponentDegree a = D
  exact Nat.sub_add_cancel fits

/-- One tag per actual exponent of the retained ideal. -/
def homogeneousTerms (D : ℕ) (A : Finset (σ → ℕ)) : A → Option σ → ℕ :=
  fun a => homogeneousTerm D a.val

/-- Divisibility in a homogenized tagged term is exactly membership
in the downward-closed ideal and a degree bound on its dehomogenization. -/
def taggedDivisorEquivLow (A : Finset (σ → ℕ)) (closed : DownwardClosed A)
    {D r : ℕ} (rD : r ≤ D) :
    TaggedDivisor (homogeneousTerms D A) r ≃ ↥(lowTerms A r) := by
  classical
  let restrict (a : Option σ → ℕ) : σ → ℕ := fun x => a (some x)
  have total (a : Exponent (Option σ) r) :
      a.val none + exponentDegree (restrict a.val) = r := by
    simpa only [Fintype.sum_option, exponentDegree, restrict] using a.property
  let toLow (a : TaggedDivisor (homogeneousTerms D A) r) : ↥(lowTerms A r) :=
    ⟨restrict a.val.val, by
      obtain ⟨z, divides⟩ := a.property
      apply Finset.mem_filter.mpr
      refine ⟨closed z.val z.property _ (fun x => divides (some x)), ?_⟩
      have sumEq := total a.val
      omega⟩
  let fromLow (b : ↥(lowTerms A r)) : TaggedDivisor (homogeneousTerms D A) r :=
    ⟨⟨homogeneousTerm r b.val, homogeneousTerm_degree r b.val
          (Finset.mem_filter.mp b.property).2⟩, by
      refine ⟨⟨b.val, (Finset.mem_filter.mp b.property).1⟩, ?_⟩
      intro x
      cases x with
      | none =>
        exact Nat.sub_le_sub_right rD _
      | some x =>
        rfl⟩
  refine ⟨toLow, fromLow, ?_, ?_⟩
  · intro a
    apply Subtype.ext
    apply Subtype.ext
    funext x
    cases x with
    | none =>
      change r-exponentDegree (restrict a.val.val) = a.val.val none
      have sumEq := total a.val
      omega
    | some x =>
      rfl
  · intro b
    exact Subtype.ext rfl

theorem taggedDivisor_homogenized_card (A : Finset (σ → ℕ)) (closed : DownwardClosed A)
    {D r : ℕ} (rD : r ≤ D) :
    Fintype.card (TaggedDivisor (homogeneousTerms D A) r) = (lowTerms A r).card := by
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (taggedDivisorEquivLow A closed rD)

/-- The Hilbert-value formula for all interior degrees. The third
summand counts exactly the appended pure powers, independently of r. -/
def idealProfile (d : ℕ) (A : Finset (σ → ℕ)) (p r : ℕ) : ℕ :=
  (lowTerms A r).card + (lowTerms A (d-r)).card + p

universe u
variable {K : Type u} [Field K]

/-- Actual coefficient-one tagged inverse form, with optional pure powers. -/
def idealTop (d : ℕ) (A : Finset (σ → ℕ)) (p : ℕ) :
    H (Vars (Option σ) (↥A) (Fin p)) K d →ₗ[K] K :=
  ordinaryTop d (form (ω := Fin p) d (homogeneousTerms (d-1) A))

/-- Exact rank of the actual apolar algebra at every interior degree. -/
theorem ideal_grade_finrank (d : ℕ) (A : Finset (σ → ℕ)) (p : ℕ)
    (closed : DownwardClosed A) (fits : ∀ a ∈ A, exponentDegree a ≤ d-1)
    (char : GoodCharacteristic K d) {r : ℕ} (r0 : 0 < r) (rd : r < d) :
    finrank K (grade (idealTop (K := K) d A p) r) = idealProfile d A p r := by
  rw [grade_finrank]
  unfold idealTop
  rw [form_apolar_degree rd.le r0 (by omega) char.scalar_nonzero
    (homogeneousTerms (d-1) A)
    (fun z => homogeneousTerm_degree (d-1) z.val (fits z.val z.property)),
    taggedDivisor_homogenized_card A closed (by omega : r ≤ d-1),
    taggedDivisor_homogenized_card A closed (by omega : d-r ≤ d-1),
    Fintype.card_fin]
  rfl

/-- One actual standard graded Artinian Gorenstein algebra realizes
the complete first-half profile over the original field. -/
theorem realized_ideal_profile {d : ℕ} (socle : 2 ≤ d) (A : Finset (σ → ℕ)) (p : ℕ)
    (closed : DownwardClosed A) (fits : ∀ a ∈ A, exponentDegree a ≤ d-1)
    (nonempty : A.Nonempty) (char : GoodCharacteristic K d) :
    Nonempty (ProfileWitness K d 1 (idealProfile d A p 1) (idealProfile d A p)) := by
  let top := idealTop (K := K) d A p
  have first : finrank K (grade top 1) = idealProfile d A p 1 :=
    ideal_grade_finrank d A p closed fits char (by decide) (by omega)
  have allAtTop : lowTerms A (d-1) = A := Finset.filter_eq_self.mpr fits
  have positive : 0 < finrank K (grade top 1) := by
    rw [first, idealProfile, allAtTop]
    have pos : 0 < A.card := Finset.card_pos.mpr nonempty
    omega
  have topNonzero := top_ne_zero_of_positive_grade top 1 positive
  let _ : FiniteDimensional K (AlgebraOf top) := algebra_finite top
  refine ⟨{
    carrier := AlgebraOf top
    source := gradedSource top topNonzero
    artinian := algebra_artinian top
    grading := ⟨standardGrading top⟩
    aboveTop := grade_above top (Nat.lt_succ_self d)
    first := first
    firstHalf := ?_ }⟩
  intro j j1 half
  exact ideal_grade_finrank d A p closed fits char (by omega) (by omega)

end

end KiwiLean.R401.HomogenizedIdealProfile
