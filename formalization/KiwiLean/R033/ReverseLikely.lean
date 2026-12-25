import KiwiLean.R033.ReverseFiniteTest

/-! Good suffixes for a weak limit from two finite-window estimates.
The height and radial tightening may fail on different exceptional
sets. No independence is needed, and the supporting prefix may be
chosen separately for each tail. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal Topology
variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [HasOuterApproxClosed Y]

theorem reverse_suffix_likely {P : ℕ → ProbabilityMeasure Y} {μ : ProbabilityMeasure Y}
    (weak : Tendsto P atTop (𝓝 μ)) {s hi J D δ : ℝ} (f : ℝ → ℝ) (y : Y → ℝ → ℝ)
    (cy : ∀ t, Continuous (fun z => y z t)) (dp : 0 ≤ D) (jp : 0 ≤ J)
    (margin : (D+1)*exp (-(1/4:ℝ)*J) ≤ δ) {ε β : ℝ}
    (cost : ∀ n : ℕ, ∀ᶠ k in atTop, ∃ U V : Set Y,
      (P k : Measure Y).real U ≤ ε ∧ (P k : Measure Y).real V ≤ β ∧
      ∀ z ∉ U ∪ V, ∃ x : ℝ → ℝ,
        (∀ t, s ≤ t → |y z t| ≤ D*exp (-(t-s)/2)) ∧
        (∀ t, t ≤ s → |x t| ≤ D*exp (-2*(s-t))) ∧
        (∀ t ∈ Icc (s-J-n) s, y z t + x t ≤ radialShave s (1/4) δ f t)) :
    let G := {z | goodReverseSuffix s hi J D (1/2) f (y z)}
    MeasurableSet G ∧ (μ : Measure Y).real Gᶜ ≤ ε+β := by
  let G := {z | goodReverseSuffix s hi J D (1/2) f (y z)}
  have ms (n) := (reverseTests_closed s hi J D f y cy n).measurableSet
  have mg : MeasurableSet G := by
    unfold G
    rw [← reverseTests_exhaust]
    exact MeasurableSet.iInter ms
  refine ⟨mg,?_⟩
  have mass (n : ℕ) : ∀ᶠ k in atTop, ENNReal.ofReal (1-(ε+β)) ≤
      (P k : Measure Y) (reverseTests s hi J D f y n) := by
    filter_upwards [cost n] with k hk
    obtain ⟨U,V,a,b,w⟩ := hk
    have sub : (reverseTests s hi J D f y n)ᶜ ⊆ U ∪ V := by
      intro z hz
      by_contra outside
      obtain ⟨x,l,h,t⟩ := w z outside
      exact hz (reverseTests_of_shave y z dp jp n margin f x l h t)
    have bound := (measureReal_mono (μ := (P k : Measure Y)) sub).trans
      ((measureReal_union_le U V).trans (add_le_add a b))
    rw [measureReal_compl (ms n),probReal_univ] at bound
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr
    exact sub_le_comm.mp bound
  have B := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp
    (reverseTests_limit weak s hi J D f y cy _ mass)
  rw [measureReal_compl mg,probReal_univ]
  exact sub_le_comm.mp B

#print axioms reverse_suffix_likely
end KiwiLean.R033
