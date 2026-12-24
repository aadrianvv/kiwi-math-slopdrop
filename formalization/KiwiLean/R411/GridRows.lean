import KiwiLean.R411.IntegerWindows

/-! # Lookup in a table of integer comparison windows -/
namespace KiwiLean.R411.RationalJets

def Verified (n : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k+4 ≤ n → ∃ t, gridOK n k 0 1 t = true

theorem verify {n : ℕ} (g : List (List (ℕ × ℕ)))
    (h : ∀ i : Fin (n-4), gridOK n (i.val+1) 0 1 (g.getD i.val []) = true) :
    Verified n := by
  intro k hk hr
  have hh := h ⟨k-1,by omega⟩
  dsimp only at hh
  rw [Nat.sub_add_cancel hk] at hh
  exact ⟨_,hh⟩

#print axioms verify
end KiwiLean.R411.RationalJets
