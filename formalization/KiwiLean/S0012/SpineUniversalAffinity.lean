import KiwiLean.S0012.SpineActualAffinity
import KiwiLean.S0012.UniversalDropBridge

/-! Literal universal strict dimension drop: no stationarity of the
tested consistent boundary rule, and no imported spine mixing theorem. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section
variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

theorem actual_exponential_affinity
    (w : Tree→ℝ) (hw : Measurable w) (hWp : ∀ T,0≤w T)
    (hwp : ∀ᵐ T ∂gw ν,0<w T) (hI : Integrable w (gw ν)) (hEW : ∫ T,w T ∂gw ν=1)
    (m η : ℝ) (hm : 1<m) (hη : 0<η) (hη' : η≤1)
    (hmean : offspringMean ν=ENNReal.ofReal m)
    (hK : (∫⁻ k,ENNReal.ofReal ((k:ℝ)^(1+η)) ∂ν)≠∞)
    (hW : (∫⁻ T,ENNReal.ofReal ((w T)^(1+η)) ∂gw ν)≠∞)
    (hSmooth : ∀ᵐ T ∂gw ν,∀ v,Legal T v→m*w (below T v)=∑ i∈Finset.range (T v),w (below T (v++[i])))
    (hP : ∀ᵐ T ∂gw ν,∀ v,Legal T v→0<w (below T v))
    (hSum : ∀ᵐ T ∂gw ν,∀ v,Legal T v→∀ k,generationTestReal (below T v) k w=m^k*w (below T v))
    (M U : Tree→Measure BoundaryRay) [∀ T,IsProbabilityMeasure (M T)] [∀ T,IsProbabilityMeasure (U T)]
    (hMM : ∀ v,Measurable (fun T => M T (addressCone v))) (hUM : ∀ v,Measurable (fun T=>U T (addressCone v)))
    (hMS : ∀ᵐ T ∂gw ν,M T (treeBoundary T)ᶜ=0)
    (hUS : ∀ᵐ T ∂gw ν,U T (treeBoundary T)ᶜ=0)
    (hMC : ∀ᵐ T ∂gw ν,∀ v,Legal T v→∀ B : Set BoundaryRay,MeasurableSet B →
      M T (B∩addressCone v)=M T (addressCone v)*M (below T v) (prependRay v ⁻¹' B))
    (hUC : ∀ᵐ T ∂gw ν,∀ v,Legal T v→∀ B : Set BoundaryRay,MeasurableSet B →
      U T (B∩addressCone v)=U T (addressCone v)*U (below T v) (prependRay v ⁻¹' B))
    (hUniform : ∀ᵐ T ∂gw ν,∀ n (v : LevelVertex T n),levelMass (U T) T n v=w (below T v.val)/(m^n*w T))
    (hne : ¬∀ᵐ T ∂gw ν,M T=U T) :
    ∃ c>0, ∀ᵐ T ∂gw ν,∀ᶠ N : ℕ in atTop,levelAffinity (M T) (U T) T N≤Real.exp (-c*(N:ℝ)) := by
  let Q:=spineLaw ν (fun U=>ENNReal.ofReal (w U))
  have hLocal : ¬∀ᵐ T ∂gw ν,∀ i,i<T []→(M T).real (addressCone [i])=(U T).real (addressCone [i]) := by
    intro h
    exact hne (ae_local_agreement_implies_global ν M U hMS hUS hMC hUC h)
  obtain ⟨i,x,hx,hxQ⟩:=positive_local_event_of_not_ae ν M U (fun T=>ENNReal.ofReal (w T))
    hw.ennreal_ofReal (hwp.mono fun _ h=>(ENNReal.ofReal_pos.mpr h).ne') hLocal
  let δ:=min x 1
  have hδ:0<δ := lt_min hx zero_lt_one
  have hδ₁ : δ≤1 := min_le_right _ _
  let A:=localDefectEvent M U i δ
  have hA:=measurable_localDefectEvent M U hMM hUM i δ
  have sub : localDefectEvent M U i x⊆A := fun T ht=>⟨ht.1,(min_le_left _ _).trans ht.2⟩
  have hApos : 0<Q A := hxQ.trans_le (measure_mono sub)
  obtain ⟨b,hb,d,hd,hAvoid⟩:=actual_exponential_defect_avoidance ν w hw hWp hwp hI hEW m η hm hη hη' hmean hK hW hSmooth hP hSum A hA hApos
  let ρ:=1-δ^2/8
  have hρ : 0<ρ := by unfold ρ; nlinarith
  have hρ' : ρ<1 := by unfold ρ; nlinarith
  let d₁:=-Real.log ρ*b/2
  have hd₁ : 0<d₁ := by unfold d₁; exact div_pos (mul_pos (neg_pos.mpr (Real.log_neg hρ hρ')) hb) (by norm_num)
  let c:=min d₁ (d/2)/2
  have hc : 0<c := by dsimp [c]; positivity
  have c1 : 2*c≤d₁ := by dsimp [c]; linarith [min_le_left d₁ (d/2)]
  have c2 : 2*c≤d/2 := by dsimp [c]; linarith [min_le_right d₁ (d/2)]
  refine ⟨c,hc,?_⟩
  filter_upwards [hP,hMC,hUC,hUniform,hAvoid] with T htP htMC htUC htUniform htAvoid
  have hlarge : ∀ᶠ N : ℕ in atTop,2≤b*(N:ℝ) ∧ Real.log 2≤c*(N:ℝ) := by
    have H := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (max (2/b) (Real.log 2/c)))
    filter_upwards [H] with N hN
    exact ⟨((div_le_iff₀ hb).mp ((le_max_left _ _).trans hN)).trans_eq (mul_comm _ _),
      ((div_le_iff₀ hc).mp ((le_max_right _ _).trans hN)).trans_eq (mul_comm _ _)⟩
  filter_upwards [htAvoid,hlarge] with N hN hlarge
  let k:=⌊b*(N:ℝ)⌋₊
  have hk : (k:ℝ)≤b*(N:ℝ) := Nat.floor_le (by positivity)
  have hk₂ : b*(N:ℝ)/2≤k := by
    have H := Nat.lt_floor_add_one (b*(N:ℝ))
    dsimp [k]; linarith [hlarge.1]
  have H := actual_affinity_at_level M U T i δ hδ hδ₁ w m (zero_lt_one.trans hm) htP htMC htUC htUniform N k
    (Real.exp (-d*(N:ℝ))) (Real.exp_nonneg _) (hN k hk)
  calc
    _ ≤ ρ^k+Real.sqrt (Real.exp (-d*(N:ℝ))) := H
    _ ≤ Real.exp (-d₁*(N:ℝ))+Real.exp (-(d/2)*(N:ℝ)) := by
      apply add_le_add
      · rw [←Real.exp_log hρ,←Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        unfold d₁
        nlinarith [mul_le_mul_of_nonpos_right hk₂ (Real.log_neg hρ hρ').le]
      · rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]; apply le_of_eq; congr 1; ring
    _ ≤ Real.exp (-(2*c)*(N:ℝ))+Real.exp (-(2*c)*(N:ℝ)) := by
      apply add_le_add <;> apply Real.exp_le_exp.mpr <;> gcongr
    _ ≤ _ := by
      rw [←two_mul,←Real.exp_log (by norm_num : (0:ℝ)<2),←Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
      exact Real.exp_le_exp.mpr (by nlinarith [hlarge.2])

#print axioms actual_exponential_affinity
end
end KiwiLean.S0012
