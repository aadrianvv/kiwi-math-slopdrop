import KiwiLean.R007.AccumulatedShellSupport
import KiwiLean.R007.DeletedUnitPrice
/-! An arbitrary baseline and genuine Gaussian family: a floor on the
individual shells implies simultaneous deletion at reciprocal geometric cost. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory
open scoped ENNReal
theorem shell_deletion_core {Ω τ ι:Type} [MeasurableSpace Ω] [Countable ι]
    {P:Measure Ω} [IsProbabilityMeasure P] {X:τ→Ω→ℝ} (hg:IsGaussianProcess X P)
    (hm:∀t,Measurable (X t)) (cen:∀t,(∫w,X t w ∂P)=0) (cv:∀t u,0≤cov[X t,X u;P])
    (t:ι→τ) (j:ι→ℕ) (k:ι→ℝ) (hk:∀i,0≤k i) {p:ℝ} (hp:0<p)
    (H:∀m:ℕ,p≤P.real {w|∀i:{i//j i=m},X (t i) w≤ -1}) (n:ℕ) :
    P.real {w|∀i:{i//¬j i<n},X (t i) w≤k i} ≤(p^n)⁻¹*P.real {w|∀i,X (t i) w≤k i} := by
  have floor(m:ℕ):p≤P.real {w|∀i:{i//j i=m},X (t i) w≤k i}:=
    (H m).trans (measureReal_mono (fun _ h i=>(h i).trans ((by norm_num :(-1:ℝ)≤0).trans (hk i)))
      (measure_ne_top P _))
  exact delete_block_price hg hm cen cv t k (fun i=>j i<n) (pow_pos hp _)
    (accumulated_shell_floor hg hm cen cv t j k hp.le floor n)
#print axioms shell_deletion_core
end KiwiLean.R007.Gaussian
