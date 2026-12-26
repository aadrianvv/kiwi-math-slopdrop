import KiwiLean.S0003.FiniteTests
import KiwiLean.S0003.SeparatedEstimate

/-! Compact-chart separated estimates from joint vacancies.
Every fixed test list requires only vacancy of all prescribed
centers and their selected offsets. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
open Arrangement

variable {α Ω ι : Type*} [LinearOrder α] [MeasurableSpace Ω]
  {E : ι → Experiment α Ω} {l : Filter ι} {k d : ℕ}
  {P : ι → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
  {G : ι → Mesh α} {A : ι → α → Set Ω}
  {D : ι → α → Chart d} {K : Set (Chart d)}
  {T : Finset (Label d) → ι → α → Finset α} {c : ℝ}

theorem atlas_separated (hd : 3 ≤ d) (cp : 0 < c)
    (hc : IsCompact K) (a : ∀ B ∈ K, 0 < jacobian B)
    (charts : ∀ᶠ i in l, ∀ x ∈ (E i).grid.sites, D i x ∈ K)
    (meas : ∀ᶠ i in l, ∀ x, MeasurableSet (A i x))
    (pos : ∀ᶠ i in l, 0 < (E i).cap)
    (sub : ∀ S, ∀ᶠ i in l, ∀ x ∈ (E i).grid.sites, T S i x ⊆ (G i).earlier x)
    {w : Label d → ℝ} (summ : Summable w)
    (extra : ∀ S, ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k, ∀ x ∈ s, ∃ u : α → Label d,
      InjOn u (↑((G i).earlier x \ T S i x) : Set α) ∧
      (∀ j ∈ (G i).earlier x \ T S i x, u j ∉ S) ∧
      ∀ j ∈ (G i).earlier x \ T S i x,
        (P i).real (joint (A i) (insert j s)) ≤ (E i).cap^k * w (u j))
    (finite : ∀ S, ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k,
      ∃ u : s → Coord d → α, (∀ x : s, T S i x = (testOffsets c S).image (u x)) ∧
      ∀ Y : s → Finset (Coord d), (∀ x, Y x ⊆ testOffsets c S) →
        |(P i).real (joint (A i) (Mesh.additions s u Y)) / (E i).cap^k -
          ∏ x : s, Mesh.jointFactor (D i) x (Y x)| ≤ ε) :
    ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k,
      |(P i).real (joint ((G i).keep (A i)) s) / (E i).cap^k -
        ∏ x ∈ s, representativeChance c (D i x)| ≤ ε := by
  refine separated_estimate (f := fun S i x => offsetTest c S (D i x))
    (g := fun i x => representativeChance c (D i x)) pos ?_ ?_ ?_ sub summ extra ?_
  · exact Eventually.of_forall fun i x _ => (test_mem hd c ∅ (D i x)).2
  · exact fun S => Eventually.of_forall fun i x _ => (test_mem hd c S (D i x)).1
  · intro ε ep
    filter_upwards [offset_approx hd cp hc a ep] with S hs
    filter_upwards [charts] with i hi
    exact fun x hx => hs _ (hi x hx)
  intro S ε ep
  let M := (2:ℝ)^((testOffsets c S).card*k)
  have mp : 0 < M := by unfold M;positivity
  filter_upwards [finite S (ε/M) (div_pos ep mp),meas] with i hi ma
  intro s hs
  obtain ⟨u,e,g⟩ := hi s hs
  have B := Mesh.finite_test_error (A i) s u hd ma e g
  have L : s.card = k := ((E i).grid.layer_mem.mp hs).1.2
  rw [L,mul_div_cancel₀ _ mp.ne'] at B
  exact B

end KiwiLean.S0003
