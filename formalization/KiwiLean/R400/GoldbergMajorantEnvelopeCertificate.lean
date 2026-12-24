import KiwiLean.R400.GoldbergMajorantEnvelopeReadout
import KiwiLean.R400.GoldbergMajorantKernelPieces

/-! The checked radix cache evaluates the original assembly on an arbitrary comparison window. -/
set_option autoImplicit false

namespace KiwiLean.R400.MajorantEnvelope

open MajorantTape GoldbergKernelPieces

theorem windowReadout_eq_of_checked_pieces (t : ℕ) (lo hi : ℤ)
    {P Q D₀ out : PackedMajorantRow} {pPowers qPowers : List PackedMajorantRow}
    {harmonics : List (PackedMajorantRow × PackedMajorantRow)} {readout : ℚ × ℚ}
    (shared : SharedRadixPowers P Q pPowers qPowers)
    (initial : initialMajorantRows t lo hi = (P, Q, D₀))
    (massP : rowMass P ≤ majorantScale) (massQ : rowMass Q ≤ majorantScale)
    (charges : harmonicPairs pPowers t lo hi = harmonics)
    (assemble : combineMajorant qPowers harmonics D₀ = out)
    (terminal : majorantReadout out = readout) :
    windowReadout t lo hi = readout := by
  obtain ⟨_, pChecked⟩ := shared.p
  obtain ⟨_, qChecked⟩ := shared.q
  have combined := assemble_eq_of_caches t lo hi P Q D₀
    (pChecked.toOriginal massP Nat.succ_pos)
    (qChecked.toOriginal massQ (fun _ => Nat.one_pos)) charges assemble
  have assembled : assembledWindow t lo hi = out := by
    unfold assembledWindow
    rw [initial]
    exact combined
  exact (congrArg majorantReadout assembled).trans terminal

end KiwiLean.R400.MajorantEnvelope

#print axioms KiwiLean.R400.MajorantEnvelope.windowReadout_eq_of_checked_pieces
