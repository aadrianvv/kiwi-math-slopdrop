import KiwiLean.S0012.SmallWCoverCost
import KiwiLean.S0012.DimensionDropEndpoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Strict full-mass Hausdorff dimension from the actual GW W smoothing
law and the remaining exponential Hellinger-affinity estimate. No
stationary law of the tested flow is imposed. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

/-- The genuine deterministic dimension saving is fixed in advance and
holds almost surely for the tested probability rule once the actual
spine has supplied an exponential affinity exponent. -/
theorem universal_drop_from_exponential_affinity
    (w : Tree→ℝ) (hw : Measurable w) (hWp : ∀ T,0≤w T) (hWpos : ∀ᵐ T ∂gw ν,0<w T)
    (ν0 : ν {0}=0) (ν1 : ν.real {1}<1) (m : ℝ) (hm : 1<m)
    (hmean : offspringMean ν=ENNReal.ofReal m)
    (hSmooth : ∀ᵐ T ∂gw ν,m*w T=∑ i∈Finset.range (T []),w (forest [] T i))
    (M U : Tree→Measure BoundaryRay) [∀ T,IsProbabilityMeasure (M T)] [∀ T,IsProbabilityMeasure (U T)]
    (hSupport : ∀ᵐ T ∂gw ν,M T (treeBoundary T)ᶜ=0)
    (hUniform : ∀ᵐ T ∂gw ν,∀ n (v : LevelVertex T n),
      levelMass (U T) T n v = w (below T v.val)/(m^n*w T))
    (c₀ : ℝ) (hc₀ : 0<c₀)
    (hAffinity : ∀ᵐ T ∂gw ν,∀ᶠ n : ℕ in atTop,levelAffinity (M T) (U T) T n ≤ Real.exp (-c₀*(n:ℝ))) :
    ∃ d : ℝ≥0, (d:ℝ)<Real.log m ∧ ∀ᵐ T ∂gw ν,
      ∃ B : Set BoundaryRay, MeasurableSet B ∧ M T Bᶜ=0 ∧ dimH B≤d := by
  have mp : 0<m := zero_lt_one.trans hm
  have lm : 0<Real.log m := Real.log_pos hm
  let a := min (c₀/2) (Real.log m/4)
  have hap : 0<a := lt_min (by positivity) (by positivity)
  have ac : a<c₀ := (min_le_left _ _).trans_lt (by linarith)
  have am : a<Real.log m := (min_le_right _ _).trans_lt (by linarith)
  obtain ⟨γ,hγ,hTail⟩:=actual_smallW_exp ν w hw hWp hWpos ν0 ν1 m a hm hap hSmooth
  let d₁ : ℝ≥0 := ⟨Real.log m-min (γ/2) (Real.log m/2),by linarith [min_le_right (γ/2) (Real.log m/2)]⟩
  let d₂ : ℝ≥0 := ⟨Real.log m-a/2,by linarith⟩
  have hd₁ : Real.log m-γ<(d₁:ℝ) := by change Real.log m-γ<Real.log m-min (γ/2) (Real.log m/2); linarith [min_le_left (γ/2) (Real.log m/2)]
  have hd₁' : (d₁:ℝ)<Real.log m := by change Real.log m-min (γ/2) (Real.log m/2)<Real.log m; linarith [lt_min (show 0<γ/2 by positivity) (show 0<Real.log m/2 by positivity)]
  have hd₂ : Real.log m-a<(d₂:ℝ) := by change Real.log m-a<Real.log m-a/2; linarith
  have hd₂' : (d₂:ℝ)<Real.log m := by change Real.log m-a/2<Real.log m; linarith
  let d := max d₁ d₂
  refine ⟨d,by simpa [d] using max_lt hd₁' hd₂',?_⟩
  have smallCost := ae_smallW_cover_cost ν w hw m a γ (d₁:ℝ) hm hap hγ hd₁ hmean hTail
  filter_upwards [hWpos,hSupport,hUniform,hAffinity,smallCost] with T ht hS hU hA hsmall
  let α := Real.log m+a
  let β := Real.log m-a
  let small (n : ℕ) := smallWeightVertices T n w (Real.exp (-a*(n:ℝ)))
  have hβ : 0<β := sub_pos.mpr am
  have hc : (α-β)/2<c₀ := by dsimp [α,β]; linarith
  have Ubound (n : ℕ) (v : LevelVertex T n) (hv : v∉small n) :
      Real.exp (-α*(n:ℝ))/w T≤levelMass (U T) T n v := by
    have H : Real.exp (-a*(n:ℝ))≤w (below T v.val) := by
      apply le_of_lt
      by_contra! h
      exact hv (by simpa [small,smallWeightVertices,neg_mul] using h)
    rw [hU n v]
    have he : Real.exp (-α*(n:ℝ))/w T=Real.exp (-a*(n:ℝ))/(m^n*w T) := by
      apply (div_eq_div_iff ht.ne' (mul_ne_zero (pow_ne_zero _ mp.ne') ht.ne')).mpr
      have E : Real.exp (-α*(n:ℝ))*m^n=Real.exp (-a*(n:ℝ)) := by
        calc
          _ = Real.exp (-α*(n:ℝ))*Real.exp ((n:ℝ)*Real.log m) := by rw [Real.exp_nat_mul,Real.exp_log mp]
          _ = _ := by rw [←Real.exp_add]; congr 1; dsimp [α]; ring
      rw [←mul_assoc,E]
    rw [he]
    exact div_le_div_of_nonneg_right H (by positivity)
  obtain ⟨B,hB,hBM,hdim⟩:=dimension_drop_of_affinity T (M T) (U T) hS small α β c₀ (w T) hβ ht hc Ubound hA d₁ d₂ hd₂ hsmall
  exact ⟨B,hB,hBM,by simpa [d] using hdim⟩

#print axioms universal_drop_from_exponential_affinity
end
end KiwiLean.S0012
