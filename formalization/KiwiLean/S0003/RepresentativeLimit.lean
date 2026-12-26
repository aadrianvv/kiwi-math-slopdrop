import KiwiLean.S0003.OmittedSum

/-! Uniform separated-tuple estimate (9). For any fixed finite test
we first pass to the small-radius limit. The omitted-offset bound is
summable uniformly in every parameter and can then be removed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003.Mesh
open Set Filter MeasureTheory

variable {α Ω ι β : Type*} [LinearOrder α] [MeasurableSpace Ω]
  {P : ι → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
  {G : ι → Mesh α} {A : ι → α → Set Ω} {l : Filter ι}
  {s : ι → Finset α} {k : ℕ} {b : ι → ℝ}
  {f : Finset β → ι → α → ℝ} {g : ι → α → ℝ}
  {T : Finset β → ι → α → Finset α}

theorem representative_limit (card : ∀ᶠ i in l, (s i).card = k)
    (pos : ∀ᶠ i in l, 0 < b i)
    (hg : ∀ᶠ i in l, ∀ x ∈ s i, g i x ∈ Icc (0:ℝ) 1)
    (hf : ∀ S, ∀ᶠ i in l, ∀ x ∈ s i, f S i x ∈ Icc (0:ℝ) 1)
    (approx : ∀ ε > (0:ℝ), ∀ᶠ S in atTop, ∀ᶠ i in l, ∀ x ∈ s i, |f S i x - g i x| ≤ ε)
    (sub : ∀ S, ∀ᶠ i in l, ∀ x ∈ s i, T S i x ⊆ (G i).earlier x)
    {w : β → ℝ} (summ : Summable w)
    (extra : ∀ S, ∀ᶠ i in l, ∀ x ∈ s i, ∃ u : α → β,
      InjOn u (↑((G i).earlier x \ T S i x) : Set α) ∧
      (∀ j ∈ (G i).earlier x \ T S i x, u j ∉ S) ∧
      ∀ j ∈ (G i).earlier x \ T S i x,
        (P i).real (joint (A i) (insert j (s i))) ≤ b i * w (u j))
    (finite : ∀ S, ∀ ε > (0:ℝ), ∀ᶠ i in l,
      |(P i).real (joint (test (A i) (T S i)) (s i)) / b i - ∏ x ∈ s i, f S i x| ≤ ε) :
    ∀ ε > (0:ℝ), ∀ᶠ i in l,
      |(P i).real (joint ((G i).keep (A i)) (s i)) / b i - ∏ x ∈ s i, g i x| ≤ ε := by
  classical
  intro ε he
  let δ := ε / (1 + 2 * k)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨U,hu⟩ := summable_iff_vanishing_norm.mp summ δ hd
  obtain ⟨S,hs,hS⟩ := ((approx δ hd).and (eventually_ge_atTop U)).exists
  filter_upwards [card, pos, hg, hf S, hs, sub S, extra S, finite S δ hd]
    with i hc hp h₁ h₂ diff ht h₃ h₄
  have B (x) (hx : x ∈ s i) :
      (∑ j ∈ (G i).earlier x \ T S i x, (P i).real (joint (A i) (insert j (s i)))) ≤
        b i * δ := by
    obtain ⟨u,inj,miss,bound⟩ := h₃ x hx
    refine omitted_sum hp x hu u inj ?_ bound
    exact fun j hj hj' => miss j hj (hS hj')
  refine (representative_error hp ht B h₂ h₁ diff h₄).trans ?_
  rw [hc]
  exact le_of_eq (by
    have H : δ * (1 + 2 * k) = ε := div_mul_cancel₀ _ (by positivity)
    linarith)

end KiwiLean.S0003.Mesh
