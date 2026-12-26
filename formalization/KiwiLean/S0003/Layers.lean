import KiwiLean.S0003.RareRates

/-! A filter for the uniform small-radius limit on separated k-tuples.
It also handles empty layers or varying sets of admissible labels. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter MeasureTheory
open scoped Topology

variable {α Ω ι : Type*} [LinearOrder α] [MeasurableSpace Ω]
  (E : ι → Experiment α Ω) (l : Filter ι) (k : ℕ)

def layers : Filter (ι × Finset α) :=
  comap Prod.fst l ⊓ principal {p | p.2 ∈ (E p.1).grid.layer k}

theorem eventually_layers {Q : ι × Finset α → Prop} :
    (∀ᶠ p in layers E l k, Q p) ↔ ∀ᶠ i in l, ∀ s ∈ (E i).grid.layer k, Q (i,s) := by
  rw [layers, eventually_inf_principal, eventually_comap]
  constructor
  · intro h
    filter_upwards [h] with i hi
    exact fun s hs => hi (i,s) rfl hs
  intro h
  filter_upwards [h] with i hi
  rintro ⟨j,s⟩ hji
  change j = i at hji
  subst j
  exact hi s

theorem layers_card : ∀ᶠ p in layers E l k, p.2.card = k :=
  (eventually_layers E l k).mpr (Eventually.of_forall fun i _ hs =>
    ((E i).grid.layer_mem.mp hs).1.2)

end KiwiLean.S0003
