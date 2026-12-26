import KiwiLean.S0003.PolarTests
import KiwiLean.S0003.LabelTail
import KiwiLean.S0003.AtlasScale

/-! Supply the omitted-site budget using the local two-ball gain.
The offset map may differ between the retained centers. Its lower
distance bound is in units of r/u. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory Arrangement
open scoped Topology

variable {α Ω ι : Type*} [LinearOrder α] [MeasurableSpace Ω] {d : ℕ}

structure LocalOffsets (E : ι → Experiment α Ω) (P : ι → Measure Ω)
    (G : ι → Mesh α) (A : ι → α → Set Ω) (T : Finset (Label d) → ι → α → Finset α)
    (distScale : ι → α → α → ℝ) (l : Filter ι) : Prop where
  chart : ∃ a : ℝ, 0 < a ∧ ∀ S, ∀ᶠ i in l, ∀ x ∈ (E i).grid.sites,
    ∃ u : α → Label d, InjOn u (↑((G i).earlier x \ T S i x) : Set α) ∧
      (∀ j ∈ (G i).earlier x \ T S i x, u j ∉ S) ∧
      ∀ j ∈ (G i).earlier x \ T S i x, a * (∑ k, |(u j k : ℝ)|) ≤ distScale i x j
  gain : ∀ k : ℕ, ∃ b C : ℝ, 0 < b ∧ 0 ≤ C ∧
    ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k, ∀ x ∈ s, ∀ j ∈ (G i).earlier x,
      (P i).real (joint (A i) (insert j s)) ≤ (E i).cap^k * (C * exp (-b * distScale i x j))

variable {E : ι → Experiment α Ω} {P : ι → Measure Ω}
  {G : ι → Mesh α} {A : ι → α → Set Ω} {D : ι → α → Chart d}
  {T : Finset (Label d) → ι → α → Finset α}
  {distScale : ι → α → α → ℝ} {l : Filter ι} {c : ℝ}

theorem LocalOffsets.tests (h : LocalOffsets E P G A T distScale l)
    (hd : 3 ≤ d) {ζ : ℝ} (zp : 0 ≤ ζ) {u : ι → ℝ} (large : Tendsto u l atTop)
    (scale : ∀ᶠ i in l, (E i).cap = exp (-Polar.baseCost d (u i) ζ))
    {K : Set (Chart d)} (hc : IsCompact K) (a : ∀ B ∈ K, 0 < jacobian B)
    (charts : ∀ᶠ i in l, ∀ x ∈ (E i).grid.sites, D i x ∈ K)
    (meas : ∀ᶠ i in l, ∀ x, MeasurableSet (A i x))
    (sub : ∀ S, ∀ᶠ i in l, ∀ x ∈ (E i).grid.sites, T S i x ⊆ (G i).earlier x)
    (state : Polar.GroupEstimate E P A D T c ζ u l) : VacancyTests E P G A D T c l := by
  refine ⟨meas,⟨K,hc,a,charts⟩,sub,?_,Polar.vacancy_finite hd zp large scale hc charts state⟩
  intro k
  obtain ⟨η,hη,labels⟩ := h.chart
  obtain ⟨b,C,hb,hC,H⟩ := h.gain k
  refine ⟨fun j => C * weight (b*η) j,(label_geometric d (mul_pos hb hη)).mul_left C,?_⟩
  intro S
  filter_upwards [labels S,H] with i hi hgain
  intro s hs x hx
  obtain ⟨v,inj,miss,dist⟩ := hi x (((E i).grid.layer_mem.mp hs).1.1 hx)
  refine ⟨v,inj,miss,?_⟩
  intro j hj
  apply (hgain s hs x hx j (Finset.mem_sdiff.mp hj).1).trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (E i).cap_nn k)
  apply mul_le_mul_of_nonneg_left _ hC
  unfold weight
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left (dist j hj) hb.le]

end KiwiLean.S0003
