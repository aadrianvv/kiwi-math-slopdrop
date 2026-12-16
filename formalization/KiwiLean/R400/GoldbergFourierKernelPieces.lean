import KiwiLean.R400.GoldbergFourierFold

/-! Fourier-only exact mode assembly, with the unchanged interval fold. -/
set_option autoImplicit false

namespace KiwiLean.R400.GoldbergKernelPieces

open NumericTape IntervalReplay FourierCheck FourierFoldTape

/-- One checked Fourier mode from the original phase values and the original
fold's running rectangles, followed by the authentic average and cap. -/
theorem checkMode_eq_of_checked_pieces (t : ℕ) (mode : ℤ)
    {samples phases : List Rectangle}
    (phaseTape : AcceptedTape (· + 1) (fun j => phaseBox mode (signedSample j)) 0 phases)
    (size : phases.length = samples.length)
    {total out : Rectangle}
    (running : FoldTrace (samples.zip phases) (Rectangle.real 0) total)
    (outward : total.divide (Rectangle.real 24) = .ok out)
    (passes : modePasses t mode out = true) : checkMode t samples mode = .ok out := by
  apply checkMode_eq_of_phaseTape t mode phaseTape size _ passes
  exact (congrArg (fun z : Rectangle => z.divide (Rectangle.real 24)) (foldl_eq_of_trace running)).trans outward

end KiwiLean.R400.GoldbergKernelPieces
