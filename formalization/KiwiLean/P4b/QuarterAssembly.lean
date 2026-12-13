import KiwiLean.P4b.QuarterCounts
import KiwiLean.P4b.QuarterLimits
import KiwiLean.P4b.QuarterPrepend

/-! Reduction from separate forward and reversed increments and arbitrary
polynomial local moment bounds to the exact Brownian quarter exponent. -/
namespace KiwiLean.P4b.Quarter
open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

structure Factorizes (B I : Ω → ℝ → ℝ) (μ : Measure Ω) : Prop where
  integer : ∀ N k : ℕ, 2 ≤ N → k ∈ sites N →
    μ.real {ω | success (B ω) (I ω) N k} = (μ.real {ω | integerTest N (I ω)})^2
  middle : ∀ N : ℕ, 2 ≤ N →
    μ.real {ω | central (B ω) (I ω) N} = (μ.real {ω | centralTest N (I ω)})^2
  sides : ∀ N k : ℕ, 2 ≤ N → k ∈ sites N → ∀ M : ℝ, 1 ≤ M →
    μ.real {ω | outer (B ω) (I ω) N M k} = (μ.real {ω | sideTest N M (I ω)})^2

def SmallTails (B I : Ω → ℝ → ℝ) (μ : Measure Ω) : Prop :=
  ∀ q : ℕ, 4 ≤ q → ∃ C : ℝ, 0 ≤ C ∧
    ∀ N k : ℕ, 2 ≤ N → k ∈ sites N → ∀ M : ℝ, 1 ≤ M →
      μ.real {ω | √N*M < |B ω k|} ≤ C/M^q ∧
      μ.real {ω | ¬localOK (B ω) (I ω) (k-1) M} ≤ C/M^q

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {B I : Ω → ℝ → ℝ}
    {α θ : ℝ} {p : ℝ → ℝ}

theorem contact_bounds (hB : ∀ t, Measurable (fun ω ↦ B ω t))
    (hI : ∀ t, 0 ≤ t → Measurable (fun ω ↦ I ω t)) (hC : ∀ ω, Continuous (I ω))
    (hα : 0 < α) (ha : Prepends B I μ α) (hw : Windows I μ p)
    (hf : Factorizes B I μ) (ht : SmallTails B I μ) (hp : ∀ T, 0 < p T) :
    ContactBounds p := by
  refine ⟨α,(α*p (log 5))^2,hα,pow_pos (mul_pos hα (hp _)) _,?_⟩
  intro q hq
  obtain ⟨C,hc,he⟩ := ht q hq
  refine ⟨C,hc,?_⟩
  intro N hN M hm hn
  have hm' : 0 < M := by linarith
  constructor
  · refine integer_expect hB hI (by positivity) ?_ (fun i hi ↦ (he N i hN hi M hm).1)
    intro i hi
    rw [hf.integer _ _ hN hi]
    exact pow_le_pow_left₀ (mul_nonneg hα.le (hp _).le) (prepend_integer ha hw hN) _
  refine continuous_expect hC hN hm'.le _ ?_ ?_ (fun i hi ↦ (he N i hN hi M hm).2)
  · rw [hf.middle N hN]
    exact pow_le_pow_left₀ (mul_nonneg hα.le (hp _).le) (prepend_central ha hw hN) _
  intro i hi
  rw [hf.sides _ _ hN hi M hm]
  exact pow_le_pow_left₀ measureReal_nonneg (prepend_side ha hw hα hm hn) _

theorem exponent (hB : ∀ t, Measurable (fun ω ↦ B ω t))
    (hI : ∀ t, 0 ≤ t → Measurable (fun ω ↦ I ω t)) (hC : ∀ ω, Continuous (I ω))
    (hα : 0 < α) (ha : Prepends B I μ α) (hw : Windows I μ p)
    (hf : Factorizes B I μ) (ht : SmallTails B I μ) (hp : ∀ T, 0 < p T)
    (hθ : Tendsto (fun T ↦ -log (p T)/T) atTop (𝓝 θ)) :
    θ = 1/4 :=
  quarter (contact_bounds hB hI hC hα ha hw hf ht hp) (Eventually.of_forall hp) hθ

#print axioms contact_bounds
#print axioms exponent
end
end KiwiLean.P4b.Quarter
