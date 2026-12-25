import KiwiLean.AuditA4

namespace KiwiLean.AuditA4

open Filter

theorem audit_a4_ranked_closure {k : ℕ} (hk : 0 < k) :
    (∀ (ι : Type) [Fintype ι] [Nonempty ι] (C : ι → Shape k) (P : Set (ι × Point)),
      infinitePacking C P → infiniteMaximal C P →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
        (k : ℝ) / (k ^ 2 - armA k ^ 2 - armB k ^ 2 : ℕ) - ε ≤
          ((occupiedSquare C P n).card : ℝ) / (n : ℝ) ^ 2) ∧
    ∃ (C : Unit → Shape k) (P : Set (Unit × Point)),
      infinitePacking C P ∧ infiniteMaximal C P ∧
      Tendsto (fun n : ℕ => ((occupiedSquare C P n).card : ℝ) / (n : ℝ) ^ 2)
        atTop (nhds ((k : ℝ) / (k ^ 2 - armA k ^ 2 - armB k ^ 2 : ℕ))) := by
  exact connected_palette_sharp_density hk

#print axioms audit_a4_ranked_closure

end KiwiLean.AuditA4
