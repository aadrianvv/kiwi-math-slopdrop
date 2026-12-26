import KiwiLean.S0003.RepresentativeLimit
import KiwiLean.S0003.Layers

/-! Uniformity over all separated tuples for the far estimate of RareRates. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter MeasureTheory
open scoped Topology

variable {α Ω ι β : Type*} [LinearOrder α] [MeasurableSpace Ω]
  {E : ι → Experiment α Ω} {l : Filter ι} {k : ℕ}
  {P : ι → Measure Ω} [∀ i, IsProbabilityMeasure (P i)]
  {G : ι → Mesh α} {A : ι → α → Set Ω}
  {f : Finset β → ι → α → ℝ} {g : ι → α → ℝ}
  {T : Finset β → ι → α → Finset α}

theorem separated_estimate
    (pos : ∀ᶠ i in l, 0 < (E i).cap)
    (hg : ∀ᶠ i in l, ∀ x ∈ (E i).grid.sites, g i x ∈ Icc (0:ℝ) 1)
    (hf : ∀ S, ∀ᶠ i in l, ∀ x ∈ (E i).grid.sites, f S i x ∈ Icc (0:ℝ) 1)
    (approx : ∀ ε > (0:ℝ), ∀ᶠ S in atTop, ∀ᶠ i in l, ∀ x ∈ (E i).grid.sites,
      |f S i x - g i x| ≤ ε)
    (sub : ∀ S, ∀ᶠ i in l, ∀ x ∈ (E i).grid.sites, T S i x ⊆ (G i).earlier x)
    {w : β → ℝ} (summ : Summable w)
    (extra : ∀ S, ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k, ∀ x ∈ s, ∃ u : α → β,
      InjOn u (↑((G i).earlier x \ T S i x) : Set α) ∧
      (∀ j ∈ (G i).earlier x \ T S i x, u j ∉ S) ∧
      ∀ j ∈ (G i).earlier x \ T S i x,
        (P i).real (joint (A i) (insert j s)) ≤ (E i).cap^k * w (u j))
    (finite : ∀ S, ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k,
      |(P i).real (joint (Mesh.test (A i) (T S i)) s) / (E i).cap^k - ∏ x ∈ s, f S i x| ≤ ε) :
    ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k,
      |(P i).real (joint ((G i).keep (A i)) s) / (E i).cap^k - ∏ x ∈ s, g i x| ≤ ε := by
  have lift {Q : ι → α → Prop} (h : ∀ᶠ i in l, ∀ x ∈ (E i).grid.sites, Q i x) :
      ∀ᶠ p in layers E l k, ∀ x ∈ p.2, Q p.1 x := by
    rw [eventually_layers]
    filter_upwards [h] with i hi
    exact fun _ hs x hx => hi x (((E i).grid.layer_mem.mp hs).1.1 hx)
  intro ε he
  refine (eventually_layers E l k (Q := fun p =>
    |(P p.1).real (joint ((G p.1).keep (A p.1)) p.2) / (E p.1).cap^k -
      ∏ x ∈ p.2, g p.1 x| ≤ ε)).mp ?_
  refine Mesh.representative_limit
    (P := fun p : ι × Finset α => P p.1) (G := fun p => G p.1)
    (A := fun p => A p.1) (T := fun S p => T S p.1)
    (f := fun S p => f S p.1) (g := fun p => g p.1) (b := fun p => (E p.1).cap ^ k)
    (layers_card E l k) ?_ (lift hg) (fun S => lift (hf S)) ?_
    (fun S => lift (sub S)) summ ?_ ?_ ε he
  · rw [eventually_layers]
    filter_upwards [pos] with i hi
    exact fun _ _ => pow_pos hi k
  · intro δ hd
    filter_upwards [approx δ hd] with S hS
    exact lift hS
  · intro S
    rw [eventually_layers]
    exact extra S
  · intro S δ hd
    rw [eventually_layers]
    exact finite S δ hd

end KiwiLean.S0003
