import KiwiLean.R400.CyclicMajorant

/-! The original raw majorant assembly, also on comparison windows. -/
set_option autoImplicit false

namespace KiwiLean.R400.MajorantEnvelope

/-- The old assembled row, not the guarded evaluator, at arbitrary endpoints. -/
def assembledWindow (t : ℕ) (lo hi : ℤ) : PackedMajorantRow :=
  let base := initialMajorantRows t lo hi
  assembleMajorantRow t lo hi base.1 base.2.1 base.2.2

def windowReadout (t : ℕ) (lo hi : ℤ) : ℚ × ℚ :=
  majorantReadout (assembledWindow t lo hi)

def WindowStrict (t : ℕ) (lo hi : ℤ) : Prop :=
  (windowReadout t lo hi).1 < (if t = 1 then (21 : ℚ) / 100 else 54 / 100) ∧
    (windowReadout t lo hi).2 < 25 / 1000

theorem windowStrict_of_readout {t : ℕ} {lo hi : ℤ} {readout : ℚ × ℚ}
    (calculated : windowReadout t lo hi = readout)
    (strict : readout.1 < (if t = 1 then (21 : ℚ) / 100 else 54 / 100) ∧ readout.2 < 25 / 1000) :
    WindowStrict t lo hi := by simpa only [WindowStrict, calculated] using strict

end KiwiLean.R400.MajorantEnvelope
