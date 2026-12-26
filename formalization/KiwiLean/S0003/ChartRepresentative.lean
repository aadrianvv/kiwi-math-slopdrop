import KiwiLean.S0003.DemboConstant
import KiwiLean.S0003.ChartContinuity
import KiwiLean.S0003.RepresentativeLimit

/-! Compact-chart version of (9). The limiting probabilities and
their uniform finite-test approximation are derived here. The inputs
are the finite centered tests and the single-extra-site estimate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Arrangement

variable {d : ℕ} {K : Set (Chart d)} {c : ℝ}

theorem representative_continuous (h : 3 ≤ d) (cp : 0 < c)
    (k : IsCompact K) (a : ∀ A ∈ K, 0 < jacobian A) :
    ContinuousOn (representativeChance c) K := by
  let inst : NeZero d := ⟨by omega⟩
  exact chart_continuous (uniform d) normal normal_cont normal_basis k a
    (betaRate_pos h) cp (by omega)

theorem offset_approx (h : 3 ≤ d) (cp : 0 < c)
    (k : IsCompact K) (a : ∀ A ∈ K, 0 < jacobian A) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ S : Finset (Label d) in atTop, ∀ A ∈ K,
      |offsetTest c S A - representativeChance c A| ≤ ε := by
  let inst : NeZero d := ⟨by omega⟩
  obtain ⟨t,n,q⟩ := finite_chart_approx (uniform d) normal normal_cont normal_basis k a
    (betaRate_pos h) cp (by omega) p
  filter_upwards [eventually_ge_atTop t] with S hs
  have B : t ⊆ negativeLabels S := fun i hi => negative_spec.mpr ⟨hs hi,n i hi⟩
  intro A hA
  obtain ⟨l,u⟩ := q _ B (fun _ hi => (negative_spec.mp hi).2) A hA
  exact (abs_of_nonneg l).le.trans u

end Arrangement
namespace Mesh
open Arrangement

variable {α Ω ι : Type*} [LinearOrder α] [MeasurableSpace Ω]
  {P : ι → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
  {G : ι → Mesh α} {A : ι → α → Set Ω} {l : Filter ι}
  {s : ι → Finset α} {k d : ℕ} {b : ι → ℝ}
  {D : ι → α → Chart d} {K : Set (Chart d)}
  {T : Finset (Label d) → ι → α → Finset α} {c : ℝ}

theorem chart_representative_limit (h : 3 ≤ d) (cp : 0 < c)
    (hc : IsCompact K) (a : ∀ B ∈ K, 0 < jacobian B)
    (charts : ∀ᶠ i in l, ∀ x ∈ s i, D i x ∈ K)
    (card : ∀ᶠ i in l, (s i).card = k)
    (pos : ∀ᶠ i in l, 0 < b i)
    (sub : ∀ S, ∀ᶠ i in l, ∀ x ∈ s i, T S i x ⊆ (G i).earlier x)
    {w : Label d → ℝ} (summ : Summable w)
    (extra : ∀ S, ∀ᶠ i in l, ∀ x ∈ s i, ∃ u : α → Label d,
      InjOn u (↑((G i).earlier x \ T S i x) : Set α) ∧
      (∀ j ∈ (G i).earlier x \ T S i x, u j ∉ S) ∧
      ∀ j ∈ (G i).earlier x \ T S i x,
        (P i).real (joint (A i) (insert j (s i))) ≤ b i * w (u j))
    (finite : ∀ S, ∀ ε > (0:ℝ), ∀ᶠ i in l,
      |(P i).real (joint (test (A i) (T S i)) (s i)) / b i -
        ∏ x ∈ s i, offsetTest c S (D i x)| ≤ ε) :
    ∀ ε > (0:ℝ), ∀ᶠ i in l,
      |(P i).real (joint ((G i).keep (A i)) (s i)) / b i -
        ∏ x ∈ s i, representativeChance c (D i x)| ≤ ε := by
  refine representative_limit (f := fun S i x => offsetTest c S (D i x))
    (g := fun i x => representativeChance c (D i x)) card pos ?_ ?_ ?_ sub summ extra finite
  · exact Eventually.of_forall fun i x _ => (test_mem h c ∅ (D i x)).2
  · exact fun S => Eventually.of_forall fun i x _ => (test_mem h c S (D i x)).1
  intro ε ep
  filter_upwards [offset_approx h cp hc a ep] with S hs
  filter_upwards [charts] with i hi
  exact fun x hx => hs _ (hi x hx)

end Mesh
end KiwiLean.S0003
