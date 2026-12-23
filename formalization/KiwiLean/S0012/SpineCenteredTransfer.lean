import KiwiLean.S0012.SpineL2Identity
import KiwiLean.S0012.GenerationForestExpectation
import Mathlib.Tactic.FunProp

/-! Transfer an exactly uniform iid sample denominator estimate to the
true Galton-Watson depth-spine averaging operator. This isolates only the
finite iid estimate, not the target theorem, as a premise. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section
variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

def weightedQuotient (A : Finset Address) (w g : Tree→ℝ) (X : A→Tree) : ℝ≥0∞ :=
  ENNReal.ofReal ((∑ v : A,w (X v)*g (X v))^2/(∑ v : A,w (X v)))

theorem measurable_weightedQuotient (A : Finset Address) (w g : Tree→ℝ)
    (hw : Measurable w) (hg : Measurable g) : Measurable (weightedQuotient A w g) := by
  unfold weightedQuotient
  apply Measurable.ennreal_ofReal
  apply Measurable.div
  · exact (Finset.measurable_sum _ fun v _=>(hw.mul hg).comp (measurable_pi_apply v)).pow_const 2
  · exact Finset.measurable_sum _ fun v _=>hw.comp (measurable_pi_apply v)

theorem weightedQuotient_generation (T : Tree) (n : ℕ) (w g : Tree→ℝ) :
    weightedQuotient (level T n) w g (levelForest (level T n) T) =
      ENNReal.ofReal ((generationTestReal T n (fun U=>w U*g U))^2/generationTestReal T n w) := by
  unfold weightedQuotient generationTestReal levelForest
  simp only [Finset.univ_eq_attach]
  rw [Finset.sum_attach (level T n) (fun v : Address=>w (below T v)*g (below T v)),Finset.sum_attach (level T n) (fun v : Address=>w (below T v))]

theorem spine_centered_transfer (w g : Tree→ℝ) (hw : Measurable w) (hg : Measurable g)
    (m : ℝ) (hm : 0<m) (n : ℕ)
    (hwp : ∀ᵐ T ∂gw ν,0<w T)
    (hSum : ∀ᵐ T ∂gw ν,generationTestReal T n w=m^n*w T)
    (C : ℝ≥0∞) (hBound : ∀ A : Finset Address, (∀ v∈A,v.length=n) →
      ∫⁻ X,weightedQuotient A w g X ∂Measure.infinitePi (fun _ : A=>gw ν) ≤ C) :
    ∫⁻ T,ENNReal.ofReal ((spineAverageReal w g n T)^2) ∂spineLaw ν (fun U=>ENNReal.ofReal (w U)) ≤
      ENNReal.ofReal ((m^n)⁻¹)*C := by
  rw [spine_depth_L2_identity ν w g hw hg m hm n hwp hSum]
  apply mul_le_mul_right
  simp_rw [← weightedQuotient_generation]
  exact generation_forest_expected_bound ν n (fun A=>weightedQuotient A w g)
    (fun A=>measurable_weightedQuotient A w g hw hg) C hBound

#print axioms spine_centered_transfer
end
end KiwiLean.S0012
