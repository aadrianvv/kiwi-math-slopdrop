import KiwiLean.R007.EndCapProductTest
import KiwiLean.R007.AbsoluteSectionBound
/-! Uniform conditional central-event price for any exact pair of end
noise records. The external normalization is the *full* original rare event
including both caps, not a probability normalized on the shortened window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Real
open scoped ENNReal
theorem cap_section_price {ι κ:Type} {μ:Measure ((κ⊕Bool)→ℝ)} {ν:Measure (ι→ℝ)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (T r:ℝ) (t k:ι→ℝ) {B α a:ℝ}
    (bp:0≤B) (aa:0≤a)
    (floor:3/4≤μ.real {x:((κ⊕Bool)→ℝ)| |x (.inr false)|<2 ∧ |x (.inr true)|<2})
    (price:∀D:ℝ,0≤D→(μ.prod ν).real (@capTest ι κ T r t (fun i=>k i+D*exp (-(1/2)*endDepth T (t i))))≤B*(1+D)^α*a) :
    ∀ x:((κ⊕Bool)→ℝ),ν.real (Prod.mk x ⁻¹' capTest T r t k) ≤
      ((4/3)*B*(1+exp (r/2)*capRadius x)^α)*a := by
  let F:=fun y:((κ⊕Bool)→ℝ)=>exp (r/2)*capRadius y
  let G:Set ((κ⊕Bool)→ℝ):={y| |y (.inr false)|<2 ∧ |y (.inr true)|<2}
  let W:=fun y:((κ⊕Bool)→ℝ)=>@capTest ι κ T r t (fun i=>k i+F y*exp (-(1/2)*endDepth T (t i)))
  have fp(y:((κ⊕Bool)→ℝ)):0≤F y:=mul_nonneg (exp_pos _).le (by dsimp [capRadius];positivity)
  have g : (0:ℝ)<μ.real G := lt_of_lt_of_le (by norm_num) floor
  have rep:∀y y' z,(y,z)∈capTest T r t k→y'∈G→(y',z)∈W y:=by
    intro y y' z test good i
    have e:=cap_replace_bound T r (t i) y y' good.1.le good.2.le
    have hit:=test i
    change capPredict T r (t i) y'+z i≤k i+F y*exp (-(1/2)*endDepth T (t i))
    change capPredict T r (t i) y+z i≤k i at hit
    dsimp only [F];linarith only [e,hit]
  intro x
  have H:=absolute_section_bound (ν:=ν) (A:=@capTest ι κ T r t k) (B:=W)
    (M:=fun y=>B*(1+F y)^α) g rep (fun y=>price _ (fp y)) x
  have minor : (1:ℝ)/(μ.real G)≤4/3 := by
    have h:=one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3/4) floor
    norm_num at h ⊢;exact h
  have nn:0≤B*(1+F x)^α*a:=mul_nonneg (mul_nonneg bp (rpow_nonneg (by linarith [fp x]) _)) aa
  exact H.trans ((mul_le_mul_of_nonneg_right minor nn).trans_eq (by dsimp [F];ring))
#print axioms cap_section_price
end KiwiLean.R007.Gaussian
