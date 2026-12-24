import KiwiLean.R400.GoldbergMajorantEnvelopeCell

/-! Three comparison windows (and a previously verified final cell
for the optimized case-one route) suffice for the old original fold. -/
set_option autoImplicit false
set_option Elab.async false

namespace KiwiLean.R400.MajorantEnvelope

open NumericTape

/-- Three windows of widths 380, 240 and 26 cover all 65 original cells. -/
theorem caseAccepted_of_three_windows (t : ℕ) (ht : t = 1 ∨ t = 2)
    (first : WindowStrict t (-323) 57) (middle : WindowStrict t 57 297)
    (last : WindowStrict t 297 323) :
    ∃ result, certifyMajorantCase t = .ok result := by
  refine certifyMajorantCase_accepted_of_cells t ?_
  rintro ⟨k, hk⟩
  change CellAccepted t k
  obtain ⟨bottom, _, top, _⟩ := shiftBounds hk
  by_cases early : k ≤ 37
  · have e : (k : ℤ) ≤ 37 := by exact_mod_cast early
    refine cellAccepted_of_window (k := k) (L := -323) (H := 57) ht hk (by norm_num) bottom ?_ (by norm_num) first
    change min 323 (-323 + 10 * (k : ℤ) + 10) ≤ 57
    exact (min_le_right _ _).trans (by omega)
  · have e : (37 : ℤ) < k := by exact_mod_cast Nat.lt_of_not_ge early
    by_cases mid : k ≤ 61
    · have m : (k : ℤ) ≤ 61 := by exact_mod_cast mid
      refine cellAccepted_of_window (k := k) (L := 57) (H := 297) ht hk (by norm_num) ?_ ?_ (by norm_num) middle
      · change 57 ≤ -323 + 10 * (k : ℤ)
        omega
      · change min 323 (-323 + 10 * (k : ℤ) + 10) ≤ 297
        exact (min_le_right _ _).trans (by omega)
    · have m : (61 : ℤ) < k := by exact_mod_cast Nat.lt_of_not_ge mid
      refine cellAccepted_of_window (k := k) (L := 297) (H := 323) ht hk (by norm_num) ?_ top (by norm_num) last
      change 297 ≤ -323 + 10 * (k : ℤ)
      omega

/-- Case one can use one wider envelope if its last actual cell
has already been checked separately. -/
theorem caseOneAccepted_of_window_and_finalCell
    (first : WindowStrict 1 (-323) 317) (last : CellAccepted 1 64) :
    ∃ result, certifyMajorantCase 1 = .ok result := by
  refine certifyMajorantCase_accepted_of_cells 1 ?_
  rintro ⟨k, hk⟩
  change CellAccepted 1 k
  by_cases early : k ≤ 63
  · have e : (k : ℤ) ≤ 63 := by exact_mod_cast early
    refine cellAccepted_of_window (k := k) (L := -323) (H := 317) (Or.inl rfl) hk (by norm_num) (shiftBounds hk).1 ?_ (by norm_num) first
    change min 323 (-323 + 10 * (k : ℤ) + 10) ≤ 317
    exact (min_le_right _ _).trans (by omega)
  · have eq : k = 64 := by omega
    exact eq.symm ▸ last

theorem majorantReplay_accepted_of_cases
    (caseOne : ∃ result, certifyMajorantCase 1 = .ok result)
    (caseTwo : ∃ result, certifyMajorantCase 2 = .ok result) :
    ∃ result, majorantReplay = .ok result := by
  obtain ⟨a, ha⟩ := caseOne
  obtain ⟨b, hb⟩ := caseTwo
  refine ⟨(a, b), ?_⟩
  exact congrArg₂
    (fun ca cb : Except String (ℕ × ℕ) => ca >>= fun x => cb >>= fun y => Except.ok (x, y))
    ha hb

end KiwiLean.R400.MajorantEnvelope

#print axioms KiwiLean.R400.MajorantEnvelope.caseAccepted_of_three_windows
#print axioms KiwiLean.R400.MajorantEnvelope.caseOneAccepted_of_window_and_finalCell
#print axioms KiwiLean.R400.MajorantEnvelope.majorantReplay_accepted_of_cases
