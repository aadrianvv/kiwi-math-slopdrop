import KiwiLean.R007.OutsidePacketPriceCore
import KiwiLean.R007.DeletedUnitPrice
import KiwiLean.R007.CentralSoftWindow
/-! Controls all exterior tests even after completely dropping an arbitrary
unit of monitoring. Relative to the full survival mass, a packet-sized bump
only costs polynomially in its height. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal

theorem outside_packet_price {Ω:Type} [MeasurableSpace Ω] {P:Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law:∀u,HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ B α:ℝ,0<B ∧ 0≤α ∧ ∀{T s D:ℝ},1≤T → 0≤s → s+1≤T → 0≤D →
    ∀{ι:Type} [Countable ι] (t k:ι→ℝ), (∀i,t i∈Icc 0 T) → (∀i,0≤k i) →
    P.real {w|∀i:{i//t i∉Icc s (s+1)},J (interior T (t i)) w≤k i+D*exp (-(1/2)*|t i-s|)} ≤
      B*(1+D)^α*P.real {w|∀i,J (interior T (t i)) w≤k i} := by
  apply outside_packet_from_prices (X:=fun T t=>J (interior T t)) _ (uniform_unit_support law)
    (central_soft_polynomial law (by norm_num : (0:ℝ)<1/2))
  intro T ι inst t k mark p hp floor
  exact delete_block_price (eval_process law (interior T)) (fun _=>eval_meas J _) (fun _=>eval_mean law _)
    (finite_covariance_nonnegative law T) t k mark hp floor
end KiwiLean.R007.Gaussian
