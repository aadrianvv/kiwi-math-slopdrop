module

public import KiwiLean.R549.Rigidity

@[expose] public section

/-!
# Equality-case adapter for R549

The rigidity theorem does not depend on these numerical inputs. This
adapter records separately the low-degree counts, large-range strict
deficits, and the two small-range exceptional checks from RIGIDITY.md.
-/

set_option autoImplicit false

namespace KiwiLean.R549

variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Supply the genuine numerical statements for the independent-set count
and the reference coefficient. The index `M` is half the order.
This structure contains no graph-decomposition or final equality assumption. -/
structure CoefficientRigidityInputs {R : Type*} [Preorder R] (d M : ℕ)
    (actual reference : ℕ → R) : Prop where
  lowDegrees : ∀ t, t ≤ 2 → t ≤ M → actual t = reference t
  degreeThree : 3 ≤ M → (actual 3 = reference 3 ↔ ¬ TriangleWitness G)
  attainedOnBlocks : BalancedBipartiteBlocks G d → ∀ t, t ≤ M → actual t = reference t
  largeTriangle : d + 3 ≤ M → ∀ t, 4 ≤ t → t ≤ M → TriangleWitness G → actual t < reference t
  largePair : d + 3 ≤ M → ∀ t, 4 ≤ t → t ≤ M →
    NeighborhoodPairWitness G → actual t < reference t
  singleBlockTriangle : M = d → ∀ t, 4 ≤ t → t ≤ M → TriangleWitness G → actual t < reference t
  degreeTwoOrderEight : d = 2 → M = 4 → ¬ BalancedBipartiteBlocks G d →
    actual 4 < reference 4

variable {G}

/-- Transfer the exact numerical rigidity estimates to the three-way equality
characterization. The small range is proved exhaustive arithmetically. -/
theorem coefficientEqualityCases {d M : ℕ} (dPositive : 0 < d) (divisible : d ∣ M)
    (regular : G.IsRegularOfDegree d) (order : Fintype.card V = 2 * M)
    {R : Type*} [Preorder R] {actual reference : ℕ → R} (inputs : CoefficientRigidityInputs G d M actual reference)
    {t : ℕ} (within : t ≤ M) :
    actual t = reference t ↔ t ≤ 2 ∨ (t = 3 ∧ ¬ TriangleWitness G) ∨
      (4 ≤ t ∧ BalancedBipartiteBlocks G d) := by
  constructor
  · intro equality
    by_cases atMostTwo : t ≤ 2
    · exact Or.inl atMostTwo
    · by_cases three : t = 3
      · subst t
        exact Or.inr (Or.inl ⟨rfl, (inputs.degreeThree within).mp equality⟩)
      · have atLeastFour : 4 ≤ t := by omega
        refine Or.inr (Or.inr ⟨atLeastFour, ?_⟩)
        by_cases large : d + 3 ≤ M
        · exact balancedBlocks_of_noWitnesses dPositive regular
            (fun triangle => (ne_of_lt (inputs.largeTriangle large t atLeastFour within triangle)) equality)
            (fun pair => (ne_of_lt (inputs.largePair large t atLeastFour within pair)) equality)
        · rcases rigiditySmallRange dPositive divisible atLeastFour within (by omega) with
            one | oneBlock | ⟨two, orderEight, four⟩
          · subst d
            exact balancedBlocks_of_degree_one regular
          · have noTriangle : ¬ TriangleWitness G :=
              fun triangle => (ne_of_lt (inputs.singleBlockTriangle oneBlock t atLeastFour within triangle)) equality
            exact balancedBlocks_of_triangleFree_card_twice_degree regular (by simpa only [oneBlock] using order)
              noTriangle
          · by_contra notBlocks
            exact (ne_of_lt (inputs.degreeTwoOrderEight two orderEight notBlocks))
              (by simpa only [four] using equality)
  · rintro (small | ⟨three, noTriangle⟩ | ⟨_, blocks⟩)
    · exact inputs.lowDegrees t small within
    · subst t
      exact (inputs.degreeThree within).mpr noTriangle
    · exact inputs.attainedOnBlocks blocks t within

/-- In the nontrivial equality range, every induced connected component is
literally isomorphic to `K_{d,d}`. -/
theorem coefficientEqualityForcesBipartiteComponents {d M : ℕ} (dPositive : 0 < d)
    (divisible : d ∣ M) (regular : G.IsRegularOfDegree d) (order : Fintype.card V = 2 * M)
    {R : Type*} [Preorder R] {actual reference : ℕ → R} (inputs : CoefficientRigidityInputs G d M actual reference)
    {t : ℕ} (atLeastFour : 4 ≤ t) (within : t ≤ M) (equality : actual t = reference t) (v : V) :
    Nonempty (G.induce {w | G.Reachable v w} ≃g completeBipartiteGraph (Fin d) (Fin d)) := by
  rcases (coefficientEqualityCases dPositive divisible regular order inputs within).mp equality with
    small | ⟨three, _⟩ | ⟨_, blocks⟩
  · omega
  · omega
  · exact everyComponentIso_of_balancedBlocks dPositive blocks v

#print axioms coefficientEqualityCases
#print axioms coefficientEqualityForcesBipartiteComponents

end KiwiLean.R549
