import KiwiLean.R007.PhysicalLowerGrid
import KiwiLean.R007.FiniteSigns
/-! An arbitrary deterministic continuous barrier, in the coordinates and
orientation of the actual positive-minus-negative physical white noises. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal Topology
theorem physical_shifted_path_mass {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀ u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (U:ℝ→ℝ→Ω→ℝ) (hc:∀T w,Continuous (fun t=>U T t w))
    (he:∀T t,(fun w=>(J (physicalLoad T t) w-J (whiteMirror (physicalLoad T t)) w)/sqrt 2)=ᵐ[P] U T t)
    {T:ℝ} (ht:0≤T) (b:ℝ→ℝ) (hb:Continuous b) :
    P {w|∀s∈Icc 0 T,0≤U T s w+b s} = P {w|∀q:ℚ,J (interior T (grid T q)) w≤b (grid T q)} :=
  (physical_lower_grid_mass law U hc he ht b hb).trans (sign_barriers law _ _)
end KiwiLean.R007.Gaussian
