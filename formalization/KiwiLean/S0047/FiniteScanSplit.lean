import KiwiLean.S0047.FiniteSevenPredicate

/-! Split a certificate scan into independent kernel reductions. -/
namespace KiwiLean.S0047.FiniteCore.Seven
noncomputable section

theorem scan_split {p : List ℕ → Hint → Bool} {ls : List (List ℕ)} {hs : List Hint}
    (n : ℕ) (first : scan p (ls.take n) (hs.take n) = true)
    (rest : scan p (ls.drop n) (hs.drop n) = true) : scan p ls hs = true := by
  induction n generalizing ls hs with
  | zero => exact rest
  | succ n ih =>
    cases ls with
    | nil => rfl
    | cons l ls =>
      cases hs with
      | nil => contradiction
      | cons h hs =>
        rw [List.take_succ_cons,List.take_succ_cons,scan,Bool.and_eq_true] at first
        rw [scan,Bool.and_eq_true]
        exact ⟨first.1, ih first.2 rest⟩

end
end KiwiLean.S0047.FiniteCore.Seven
