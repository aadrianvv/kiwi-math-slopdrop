import KiwiLean.R400.GoldbergMajorantEnvelopeGuard
import KiwiLean.R400.GoldbergMajorantNumericTape

/-!
# Six envelopes suffice for the complete original majorant acceptance

These are comparison windows, not new guarded cells. Their initial masses
need not satisfy the original .27/.32 limits; those limits were proved
uniformly for the actual cells. The weaker mass ≤ scale is enough to check
an envelope's identical rounded-convolution evaluator through its radix tape.
-/
set_option autoImplicit false
set_option Elab.async false

namespace KiwiLean.R400.MajorantEnvelope

open NumericTape

private theorem cellReadout_eq {t k : ℕ} (ht : t = 1 ∨ t = 2) (hk : k < 65) :
    replayMajorantCell t k = .ok (windowReadout t (shiftLower k) (shiftUpper k)) := by
  unfold replayMajorantCell windowReadout
  exact congrArg
    (fun a : Except String PackedMajorantRow => a >>= fun row => Except.ok (majorantReadout row))
    (replayMajorantCellRow_eq_assembledWindow ht hk)

theorem cellAccepted_of_window {t k : ℕ} {L H : ℤ} (ht : t = 1 ∨ t = 2) (hk : k < 65)
    (Lmin : -323 ≤ L) (lower : L ≤ shiftLower k) (upper : shiftUpper k ≤ H) (Hmax : H ≤ 323)
    (strict : WindowStrict t L H) :
    CellAccepted t k := by
  have ordered := (shiftBounds hk).2.1
  have compare : (windowReadout t (shiftLower k) (shiftUpper k)).1 ≤ (windowReadout t L H).1 ∧
      (windowReadout t (shiftLower k) (shiftUpper k)).2 ≤ (windowReadout t L H).2 := by
    unfold windowReadout assembledWindow
    exact assembledReadout_le_of_widen t Lmin lower ordered upper Hmax
  exact cellAccepted_of_exact (cellReadout_eq ht hk)
    ⟨compare.1.trans_lt strict.1, compare.2.trans_lt strict.2⟩

end KiwiLean.R400.MajorantEnvelope

#print axioms KiwiLean.R400.MajorantEnvelope.cellAccepted_of_window
