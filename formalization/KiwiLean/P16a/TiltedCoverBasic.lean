module

public import KiwiLean.P16a.TiltedMean

/-! Scale of the reservoirs used for tilted prime weights. -/

@[expose] public section
namespace KiwiLean.P16a.Tilted
open Real

noncomputable def reserve (d : ℝ) : ℕ := ⌈10^10 * exp (d+10000) / d⌉₊

end KiwiLean.P16a.Tilted
