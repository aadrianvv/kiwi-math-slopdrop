import KiwiLean.R401.AdjacentDropClosedForms
import KiwiLean.R401.FirstDropBinaryPrefix
import KiwiLean.R401.AdjacentDropProved

/-!
# R401 §7: exact first-drop minimum and the universal descending-half bound

The binary colex shadow theorem reduces the genuine least-q problem
to q=i+3. Substitute this into the independently proved exact adjacent
minimum for actual Artinian Gorenstein algebras. For a descending-half
chain, apply that result to its last pair, then pay one for each
preceding strict drop. Existence of a whole descending-half chain is
not inferred from the adjacent-pair realization.
-/

namespace KiwiLean.R401.FirstDropClosedFormProved

open Set Finset Module
open AdjacentDropMinimum AdjacentDropProved AdjacentDropClosedForms FirstDropBinaryPrefix
open GorensteinProjection PencilNecessity

open scoped BigOperators

noncomputable section

theorem ordinaryShadow_first_binary {D l q : ℕ}
    (qPos : 0 < q) (lD : l ≤ D) (fit : q ≤ D+1) :
    ordinaryShadow D l q = min (l+1) q := by
  unfold ordinaryShadow
  cases q with
  | zero => omega
  | succ q => exact binary_initialPrefix_shadow_card (v := q) lD fit

/-- This is Reader's actual least admissible ordinary colex cutoff,
not a separate numerical minimization. -/
theorem minimumQ_first_strict {D i : ℕ} (room : i+2 ≤ D) :
    minimumQ (δ := 1) (show i+1 < D by omega) (by decide) = i+3 := by
  let q := minimumQ (δ := 1) (show i+1 < D by omega) (by decide)
  have qLeast : IsLeast {k : ℕ | Admissible D (i+1) 1 k} q :=
    minimumQ_isLeast (by omega) (by decide)
  have lD : i+1 ≤ D := by omega
  have chosen : Admissible D (i+1) 1 (i+3) := by
    refine ⟨by omega, ?_⟩
    rw [ordinaryShadow_first_binary (by omega) lD (by omega), min_eq_left (by omega)]
    omega
  apply le_antisymm (qLeast.2 chosen)
  by_contra! early
  have actual := qLeast.1
  have shade : ordinaryShadow D (i+1) q = q := by
    rw [ordinaryShadow_first_binary actual.1 lD (by omega), min_eq_right (by omega)]
  have gain := actual.2
  rw [shade] at gain
  omega

theorem leastCost_first_strict {d i : ℕ} (half : 2*(i+1) ≤ d) :
    leastCost (δ := 1) half (by decide) = firstDropCost d i := by
  have room : i+2 ≤ d-i := by omega
  unfold leastCost
  rw [minimumQ_first_strict room]
  unfold profileCost firstDropCost
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
  · intro l hl
    have lD : l ≤ d-i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    exact ordinaryShadow_first_binary (by omega) lD (by omega)
  · intro l hl
    have li : l ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    exact ordinaryShadow_first_binary (by omega) (by omega) (by omega)

universe u
variable {K : Type u} [Field K]

/-- Literal original-field Artinian witnesses: the first strict drop
is possible precisely above the displayed closed-form threshold. -/
theorem permits_first_strict_drop_iff {d i n : ℕ}
    (char : GoodCharacteristic K d) (iPos : 0 < i) (half : 2*(i+1) ≤ d) :
    (∃ s, s < n ∧ Nonempty (ProjectionWitness K d i (i+1) n s)) ↔
      d*(i+3)-i^2-3*i+1 ≤ n := by
  rw [← firstDropCost_closed half, ← leastCost_first_strict half,
    ← permits_adjacent_drop_iff char iPos half (δ := 1) (by decide)]
  constructor <;> rintro ⟨s, le, witnessed⟩ <;> exact ⟨s, by omega, witnessed⟩

/-- The universal lower bound for a *genuine* descending first half.
The last pair is a witness in the actual algebra, so the adjacent
minimum is applied without a hypothetical numerical profile. -/
theorem descending_source_lower {A : Type u} [CommRing A] [Algebra K A]
    [FiniteDimensional K A] {d : ℕ} (char : GoodCharacteristic K d) (socle : 4 ≤ d)
    (S : GradedSource K A d) (artinian : IsArtinianRing A)
    (grading : Nonempty (GradedAlgebra S.piece)) (aboveTop : S.piece (d+1) = ⊥)
    (descending : ∀ t, 2 ≤ t → t ≤ d/2 →
      finrank K (S.piece t) < finrank K (S.piece (t-1))) :
    firstDropCost d (d/2-1) + (d/2-2) ≤ finrank K (S.piece 1) := by
  let i := d/2-1
  let h (t : ℕ) := finrank K (S.piece t)
  have iPos : 0 < i := by dsimp [i]; omega
  have half : 2*(i+1) ≤ d := by dsimp [i]; omega
  have last : h (i+1) < h i := by
    have strict := descending (i+1) (by omega) (by dsimp [i]; omega)
    have shift := congrArg (fun j : ℕ => h (i+1) < h j) (show i+1-1=i by omega)
    exact Eq.mp shift strict
  let W : ProjectionWitness K d i (i+1) (h i) (h (i+1)) :=
    { carrier := A
      source := S
      artinian := artinian
      grading := grading
      aboveTop := aboveTop
      first := rfl
      second := rfl }
  have bound := leastCost_le_of_projectionWitness char iPos half (δ := 1) (by decide) W (by omega)
  rw [leastCost_first_strict half] at bound
  exact descending_half_lower_of_last_pair (h := h) socle descending bound

/-- The displayed §7 closed form as one natural-valued function. -/
def parityMinimum (d : ℕ) : ℕ :=
  let f := d/2
  if d % 2 = 0 then f^2+4*f+1 else f^2+5*f+3

theorem descending_threshold_eq_parity {d : ℕ} (socle : 4 ≤ d) :
    firstDropCost d (d/2-1) + (d/2-2) = parityMinimum d := by
  let f := d/2
  have hf : 2 ≤ f := by dsimp [f]; omega
  by_cases even : d % 2 = 0
  · have shape : d = 2*f := by dsimp [f]; omega
    unfold parityMinimum
    rw [ite_eq_left even]
    change firstDropCost d (f-1)+(f-2) = f^2+4*f+1
    rw [shape]
    exact descending_half_threshold_even hf
  · have shape : d = 2*f+1 := by dsimp [f]; omega
    unfold parityMinimum
    rw [ite_eq_right even]
    change firstDropCost d (f-1)+(f-2) = f^2+5*f+3
    rw [shape]
    exact descending_half_threshold_odd hf

/-- The explicitly defined numerical candidate has exactly the
head value needed by the actual homogenized realization. -/
theorem descending_half_candidate_parity {d : ℕ} (socle : 4 ≤ d) :
    candidateHilbert d (d/2-1) 1 = parityMinimum d :=
  (descending_half_candidate_value socle).trans (descending_threshold_eq_parity socle)

/-- Closed-form lower bound for the first entry of an actual descending
half, not just necessity for the printed candidate. -/
theorem descending_source_parity_lower {A : Type u} [CommRing A] [Algebra K A]
    [FiniteDimensional K A] {d : ℕ} (char : GoodCharacteristic K d) (socle : 4 ≤ d)
    (S : GradedSource K A d) (artinian : IsArtinianRing A)
    (grading : Nonempty (GradedAlgebra S.piece)) (aboveTop : S.piece (d+1) = ⊥)
    (descending : ∀ t, 2 ≤ t → t ≤ d/2 →
      finrank K (S.piece t) < finrank K (S.piece (t-1))) :
    parityMinimum d ≤ finrank K (S.piece 1) := by
  rw [← descending_threshold_eq_parity socle]
  exact descending_source_lower char socle S artinian grading aboveTop descending

end

end KiwiLean.R401.FirstDropClosedFormProved
