import KiwiLean.P4a.MolchanUpper
import KiwiLean.P4a.MolchanSqueeze

/-! Identification of a one-sided persistence exponent, on the full
continuous time interval and with the original level-one barrier. -/
namespace KiwiLean.P4a.Molchan
open KiwiLean.P4b

theorem exponent {h : ℝ} (F : FBM h) (hh : 0 < h) (hh' : h < 1)
    {θ : ℝ} (hs : HasLevelRate (fun ω t ↦ F.B t ω) F.μ θ) :
    θ = 1-h :=
  squeeze (p := prob F) hh hh' (mean_pos F hh) hs.1 hs.2 (lower F hh) (upper F hh)

#print axioms exponent
end KiwiLean.P4a.Molchan
