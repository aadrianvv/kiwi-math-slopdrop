import KiwiLean.P6c.SortedOptimizer
import KiwiLean.P6c.SortedRelabel

/-! The sorted optimizer classification on arbitrary finite center sets.
The eventual threshold does not depend on the names of the centers. -/
namespace KiwiLean.P6c.Global
open Filter

variable {r N m : ℕ}

theorem labeled_iff_reindex {u : Fin r → ℕ}
    (hu : ∀ v, SortedMax N m v ↔ v = u)
    {A : Type} [DecidableEq A] [Fintype A] (hr : Fintype.card A = r) (d : A → ℕ) :
    LabeledMax N m d ↔ ∃ e : Fin r ≃ A, d ∘ e = u := by
  constructor
  · intro hd
    obtain ⟨e, _, he⟩ := sortedMax_of_labeled hr hd
    exact ⟨e, (hu _).mp he⟩
  · rintro ⟨e, he⟩
    exact labeled_of_sortedMax e ((hu _).mpr he)

theorem eventual_labeled_affine (hr : 2 ≤ r) (a b : ℚ)
    (ha : (r:ℚ) - 1 < a) (har : a < r) :
    Filter.Eventually (fun N : ℕ ↦ ∀ m : ℕ, (m:ℚ) = a * ((N:ℚ) + r) + b →
      ∀ (A : Type) [DecidableEq A] [Fintype A], Fintype.card A = r →
        ∀ d : A → ℕ, LabeledMax N m d ↔
          ∃ e : Fin r ≃ A, d ∘ e = selected r N m ((r:ℚ) - a)) atTop := by
  filter_upwards [eventual_affine_max hr a b ha har] with N h
  intro m hm A _ _ hA d
  exact labeled_iff_reindex (h m hm) hA d

theorem eventual_labeled_shortfall (hr : 0 < r) {c : ℕ} (hc : 0 < c) :
    Filter.Eventually (fun N : ℕ ↦ ∀ m : ℕ, m + c = r * N →
      ∀ (A : Type) [DecidableEq A] [Fintype A], Fintype.card A = r →
        ∀ d : A → ℕ, LabeledMax N m d ↔
          ∃ e : Fin r ≃ A, d ∘ e = rounded r m) atTop := by
  filter_upwards [eventual_fixed_shortfall hr hc] with N h
  intro m hm A _ _ hA d
  exact labeled_iff_reindex (h m hm) hA d

#print axioms eventual_labeled_affine
#print axioms eventual_labeled_shortfall
end KiwiLean.P6c.Global
