import KiwiLean.S0012.SpineHighVisitMeasurable

/-! Almost sure exponential high-state occupation mass for the genuine
finite-depth U path, in the original (not size-biased) GW probability. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section
variable (ν : Measure ℕ) [IsProbabilityMeasure ν]
theorem actual_high_visits_ae (w : Tree→ℝ) (hw : Measurable w) (hWp : ∀ T,0≤w T)
    (hwp : ∀ᵐ T ∂gw ν,0<w T) (hI : Integrable w (gw ν)) (hEW : ∫ T,w T ∂gw ν=1)
    (m η u : ℝ) (hm : 1<m) (hη : 0<η) (hη' : η≤1) (hu : 0<u)
    (hmean : offspringMean ν=ENNReal.ofReal m)
    (hK : (∫⁻ k,ENNReal.ofReal ((k:ℝ)^(1+η)) ∂ν)≠∞)
    (hW : (∫⁻ T,ENNReal.ofReal ((w T)^(1+η)) ∂gw ν)≠∞)
    (hSmooth : ∀ᵐ T ∂gw ν,∀ v,Legal T v→m*w (below T v)=∑ i∈Finset.range (T v),w (below T (v++[i]))) :
    ∃ R>0, ∃ c>0, ∀ᵐ T ∂gw ν,∀ᶠ n : ℕ in atTop,
      highVisitMass w m R u n T≤ENNReal.ofReal (Real.exp (-c*(n:ℝ))) := by
  obtain ⟨R,hR,c,hc,hBound⟩:=actual_high_visits_exp ν w hw hWp hwp hI hEW m η u hm hη hη' hu hmean hK hW hSmooth
  let Q:=spineLaw ν (fun U=>ENNReal.ofReal (w U))
  have hs : ∀ᵐ T ∂Q,∀ᶠ n : ℕ in atTop,highVisitMass w m R u n T≤ENNReal.ofReal (Real.exp (-(c/2)*(n:ℝ))) :=
    ae_exponential_from_mean Q (fun n=>highVisitMass w m R u n) (fun n=>measurable_highVisitMass w hw m R u n) 2 c (by norm_num) hc hBound
  have H := (spineLaw_ae_iff ν (fun U=>ENNReal.ofReal (w U)) hw.ennreal_ofReal
    (hwp.mono fun _ h=>(ENNReal.ofReal_pos.mpr h).ne') _).mp hs
  exact ⟨R,hR,c/2,by positivity,H⟩

#print axioms actual_high_visits_ae
end
end KiwiLean.S0012
