import KiwiLean.R404.ReservoirFourthMomentLimit

/-! Uniformity over admissible record families follows from an arbitrary
choice of one record per row. The resulting cutoff is independent of the
record and the physical lattice scale, provided the budgets are uniform. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Complex Finset
open scoped ENNReal BigOperators Topology

namespace KiwiLean.R404

theorem eventually_forall_records
    {α : ℕ → Type*} [∀ k, Nonempty (α k)] (P : ∀ k, α k → Prop)
    (H : ∀ f : ∀ k, α k, ∀ᶠ k in atTop, P k (f k)) :
    ∀ᶠ k in atTop, ∀ x, P k x := by
  classical
  let f (k : ℕ) : α k := if h : ∃ x, ¬ P k x then Classical.choose h
    else Classical.choice inferInstance
  filter_upwards [H f] with k hk x
  by_contra hn
  have hex : ∃ x, ¬ P k x := ⟨x, hn⟩
  have hbad : ¬ P k (f k) := by
    simpa only [f,dite_eq_left hex] using Classical.choose_spec hex
  exact hbad hk

theorem uniform_positive_reservoir_records
    {α : ℕ → Type*} [∀ k, Nonempty (α k)]
    (S X : ∀ k, α k → ℝ)
    (hs : ∀ k x, 0 < S k x)
    (H : ∀ f : ∀ k, α k, Tendsto (fun k => S k (f k) * X k (f k)) atTop
      (𝓝 (Real.sqrt (2*Real.pi)/(2*Real.pi)))) :
    ∀ᶠ k in atTop, ∀ x, Real.sqrt (2*Real.pi)/(4*Real.pi*S k x) ≤ X k x := by
  apply eventually_forall_records
  intro f
  exact eventually_positive_from_scaled_reservoir_limit
    (fun k => X k (f k)) (fun k => S k (f k)) (fun k => hs k (f k)) (H f)

#print axioms eventually_forall_records
#print axioms uniform_positive_reservoir_records

end KiwiLean.R404
