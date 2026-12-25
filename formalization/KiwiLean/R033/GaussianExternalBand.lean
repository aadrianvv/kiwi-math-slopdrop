import KiwiLean.R007.GaussianBlockPrice
/-! Anti-grazing for a second, distinct Gaussian test family under an
arbitrarily rare survival event. The target need not be included among
the reference tests. No disintegration of an infinite limiting path is
required for this estimate; the ordinary unit floor is the only cost. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped ENNReal

theorem external_gaussian_band {Ω ι κ T:Type}[MeasurableSpace Ω][Countable ι][Countable κ]
    {P:Measure Ω}[IsProbabilityMeasure P]{X:T→Ω→ℝ}(G:IsGaussianProcess X P)
    (m:∀i,Measurable (X i))(cen:∀i,(∫z,X i z ∂P)=0)(pos:∀i j,0≤cov[X i,X j;P])
    (t:ι→T)(u:κ→T)(b:ι→ℝ){p e:ℝ}(pp:0<p)(p1:p≤1)(e0:0≤e)(e1:2*e≤1)
    (floor:p≤P.real {z|∀i,X (u i) z≤ -1}):
    let A:={z|∀i,X (t i) z≤b i}
    let B:=fun y:ℝ=>{z|∀i,X (u i) z≤y}
    P.real (A∩B e)-P.real (A∩B (-e))≤2*(-log p)*e*P.real A:=by
  let A:={z|∀i,X (t i) z≤b i}
  let B:=fun y:ℝ=>{z|∀i,X (u i) z≤y}
  have bound:=KiwiLean.R007.Gaussian.gaussian_block_band G m cen pos t u b (fun _=>e) (fun _=>e0) pp
    (show 0≤2*e by positivity) e1 floor
  dsimp only at bound
  simp only [add_zero,show e+-(2*e)= -e by ring] at bound
  change P.real (A∩B e)-P.real (A∩B (-e))≤(-log p)*(2*e)*P.real (A∩B e) at bound
  have K:0≤(-log p)*(2*e):=mul_nonneg (neg_nonneg.mpr (log_nonpos pp.le p1)) (by positivity)
  have Q:=mul_le_mul_of_nonneg_left (measureReal_mono (inter_subset_left (s:=A) (t:=B e)) (measure_ne_top P _)) K
  exact bound.trans (Q.trans_eq (by ring))
#print axioms external_gaussian_band
end KiwiLean.R033
