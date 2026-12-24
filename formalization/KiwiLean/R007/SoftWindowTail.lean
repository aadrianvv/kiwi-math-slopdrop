import KiwiLean.R007.ShellSupport
import KiwiLean.R007.GeometricZoneTail
import KiwiLean.R007.ClippedGeometricBudget
/-! Full survival and endpoint-truncated soft survival are within a
relative factor tending to one uniformly in the window length. No
normalization by a guessed persistence constant is used. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal
open scoped ENNReal
theorem finite_soft_tail {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)} (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {η : ℝ} (hη : 0<η) :
    ∃ c : ℝ, 0≤c ∧ ∀ {T D : ℝ}, 1≤T → 0≤D → ∀ (L : ℕ)
    {ι : Type} [Countable ι] (t k : ι → ℝ), (∀ i,t i∈Icc 0 T) → (∀ i,0≤k i) →
    P.real {w | ∀ i, J (interior T (t i)) w ≤ k i+D*exp (-η*endDepth T (t i))} ≤
      exp (c*D*exp (-η)^L/(1-exp (-η))) *
      P.real {w | ∀ i, J (interior T (t i)) w ≤ k i+
        if ⌊endDepth T (t i)⌋₊ < L then D*exp (-η*endDepth T (t i)) else 0} := by
  obtain ⟨p,hp,p1,H⟩ := shell_support law
  let c := -log p
  have hc : 0≤c := neg_nonneg.mpr (log_nonpos hp.le p1)
  refine ⟨c,hc,?_⟩
  intro T D hT hD L ι _ t k ht hk
  exact geometric_zone_tail (eval_process law (interior T)) (fun _=>eval_meas J _)
    (fun _=>eval_mean law _) (finite_covariance_nonnegative law T)
    hp p1 hη hD L t k (fun i=>endDepth T (t i)) hk (fun i=>endDepth_mem (ht i))
    (fun j=>H hT (fun i:{i//⌊endDepth T (t i)⌋₊=j}=>t i) j (fun i=>ht i) (fun i=>i.property))
#print axioms finite_soft_tail
end KiwiLean.R007.Gaussian
