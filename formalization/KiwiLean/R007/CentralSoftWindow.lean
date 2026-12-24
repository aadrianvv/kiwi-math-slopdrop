import KiwiLean.R007.CentralShellSupport
import KiwiLean.R007.GeometricZonePrice
import KiwiLean.R007.ClippedGeometricBudget
/-! The uniform relative cost of a noise-resampling bump around *any* local
sheet, including near the edge. The baseline may be a nonconstant soft barrier.
This gives the polynomial factor needed for the conditioning estimate. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
include law

theorem central_soft_polynomial {η : ℝ} (hη : 0<η) :
    ∃ B α : ℝ, 0<B ∧ 0≤α ∧ ∀ {T D s : ℝ}, 1≤T → 0≤D → s∈Icc 0 T →
    ∀ {ι : Type} [Countable ι] (t k : ι → ℝ), (∀ i, t i∈Icc 0 T) → (∀ i, 0≤k i) →
    P.real {w | ∀ i, J (interior T (t i)) w ≤ k i + D*exp (-η*|t i-s|)} ≤
      B*(1+D)^α*P.real {w | ∀ i, J (interior T (t i)) w ≤ k i} := by
  obtain ⟨p,hp,p1,H⟩ := central_shell_support law
  let c := -log p
  let L := 1+1/(1-exp (-η))
  have hc : 0≤c := neg_nonneg.mpr (log_nonpos hp.le p1)
  refine ⟨exp (c*L),c/η,exp_pos _,div_nonneg hc hη.le,?_⟩
  intro T D s hT hD hs ι _ t k ht hk
  exact geometric_zone_price (eval_process law (interior T)) (fun _=>eval_meas J _)
    (fun _=>eval_mean law _) (finite_covariance_nonnegative law T)
    hp p1 hη hD t k (fun i=>|t i-s|) hk (fun i=>center_depth_mem (ht i) hs)
    (fun j=>H hT (fun i:{i//⌊|t i-s|⌋₊=j}=>t i) s j (fun i=>ht i) (fun i=>i.property))
#print axioms central_soft_polynomial
end KiwiLean.R007.Gaussian
