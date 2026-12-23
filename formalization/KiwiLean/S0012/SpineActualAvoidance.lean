import KiwiLean.S0012.SpineDefectAvoid

/-! Actual finite-power GW spine visits every positive Q-measure defect
set at positive linear rate outside exponentially small path mass. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section
variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

theorem actual_exponential_defect_avoidance
    (w : Tree→ℝ) (hw : Measurable w) (hWp : ∀ T,0≤w T)
    (hwp : ∀ᵐ T ∂gw ν,0<w T) (hI : Integrable w (gw ν)) (hEW : ∫ T,w T ∂gw ν=1)
    (m η : ℝ) (hm : 1<m) (hη : 0<η) (hη' : η≤1)
    (hmean : offspringMean ν=ENNReal.ofReal m)
    (hK : (∫⁻ k,ENNReal.ofReal ((k:ℝ)^(1+η)) ∂ν)≠∞)
    (hW : (∫⁻ T,ENNReal.ofReal ((w T)^(1+η)) ∂gw ν)≠∞)
    (hSmooth : ∀ᵐ T ∂gw ν,∀ v,Legal T v→m*w (below T v)=∑ i∈Finset.range (T v),w (below T (v++[i])))
    (hP : ∀ᵐ T ∂gw ν,∀ v,Legal T v→0<w (below T v))
    (hSum : ∀ᵐ T ∂gw ν,∀ v,Legal T v→∀ k,generationTestReal (below T v) k w=m^k*w (below T v))
    (A : Set Tree) (hA : MeasurableSet A) (hApos : 0<spineLaw ν (fun U=>ENNReal.ofReal (w U)) A) :
    ∃ b>0, ∃ d>0, ∀ᵐ T ∂gw ν,∀ᶠ N : ℕ in atTop,
      ∀ k : ℕ,(k:ℝ)≤b*(N:ℝ)→defectAvoidMass w m A N k T≤ENNReal.ofReal (Real.exp (-d*(N:ℝ))) := by
  let Q:=spineLaw ν (fun U=>ENNReal.ofReal (w U))
  let : IsProbabilityMeasure Q:=spineLaw_probability ν _ hw.ennreal_ofReal (by
    rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hWp),hEW,ENNReal.ofReal_one])
  let q:=Q Aᶜ
  have hq : q<1 := by unfold q; rw [measure_compl hA (measure_ne_top _ _),measure_univ]; exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hApos.ne'
  have hSum' (k : ℕ) : ∀ᵐ T ∂gw ν,generationTestReal T k w=m^k*w T:=hSum.mono fun T h=>by simpa using h [] (legal_nil T) k
  obtain ⟨ρ,hρ,hρ',hCut⟩:=actual_strict_cutoff ν w hw hWp hwp hI hEW m hm hmean hSum' q hq
  let t:=(1-ρ)/2
  let r:=ρ+t
  have ht : 0<t := by unfold t; linarith
  have ht' : t<1 := by unfold t; linarith
  have hr : 0<r := by unfold r; positivity
  have hr' : r<1 := by unfold r t; linarith
  let a:=Real.log r/(2*Real.log t)
  have ha : 0<a := div_pos_of_neg_of_neg (Real.log_neg hr hr') (by linarith [Real.log_neg ht ht'])
  have hChoice : Real.log t*a=Real.log r/2 := by unfold a; field_simp [(Real.log_neg ht ht').ne]
  obtain ⟨R,hR,dH,hdH,hHigh⟩:=actual_high_visits_ae ν w hw hWp hwp hI hEW m η (a/8) hm hη hη' (by positivity) hmean hK hW hSmooth
  let D : Set Tree := {U|w U≤R}∩Aᶜ
  have hD : MeasurableSet D := (measurableSet_le hw measurable_const).inter hA.compl
  obtain ⟨n,hn,hN⟩:=hCut D hD R hR.le (fun _ h=>h.1) (measure_mono Set.inter_subset_right)
  have hTilt := literal_tilted_norm ν w hw hWp hwp m hm hmean n (hSum' n) D hD ρ t hρ ht.le hN
  have hIter := literal_tilted_iteration Q w hw D hD n ρ t hρ ht.le hTilt
  let c:=-Real.log r/2
  have hc : 0<c := by unfold c; linarith [Real.log_neg hr hr']
  have hOffset (s : ℕ) : ∀ᵐ T ∂Q,∀ᶠ j : ℕ in atTop,
      offsetAvoidMass w m D n s j a T≤ENNReal.ofReal (Real.exp (-(c/2)*(j:ℝ))) := by
    refine ae_exponential_from_mean Q (fun j=>offsetAvoidMass w m D n s j a) (fun j=>measurable_offsetAvoidMass w hw m D hD n s j a) 1 c (by norm_num) hc ?_
    intro j
    have H := offset_aversion_rate ν w hw hWp hwp hI hEW m hm hmean D hD n s j t r a ht ht' hr hr' hChoice hP hSum (hIter j)
    have e : -c*(j:ℝ)=Real.log r/2*(j:ℝ) := by dsimp [c]; ring
    simpa only [Q,←e,neg_mul,one_mul] using H
  have hOffsetAll : ∀ᵐ T ∂gw ν,∀ s : ℕ,∀ᶠ j : ℕ in atTop,
      offsetAvoidMass w m D n s j a T≤ENNReal.ofReal (Real.exp (-(c/2)*(j:ℝ))) :=
    (spineLaw_ae_iff ν _ hw.ennreal_ofReal (hwp.mono fun _ h=>(ENNReal.ofReal_pos.mpr h).ne') _).mp (ae_all_iff.mpr hOffset)
  let dL := (c/2)/(4*n)
  have hdL : 0<dL := by unfold dL; positivity
  let d:=min dH dL/2
  have hd : 0<d := by dsimp [d]; positivity
  refine ⟨a/8,by positivity,d,hd,?_⟩
  filter_upwards [hP,hSum,hHigh,hOffsetAll] with T htP htSum htH htO
  have hLow:=whole_avoid_from_offset_rates w hWp m (zero_lt_one.trans hm) D n hn a (c/2) ha (by positivity) T htP htSum (fun s _=>htO s)
  have dH2 : 2*d≤dH := by unfold d; linarith [min_le_left dH dL]
  have dL2 : 2*d≤dL := by unfold d; linarith [min_le_right dH dL]
  have hlarge : ∀ᶠ N : ℕ in atTop,Real.log 2≤d*(N:ℝ) := by
    have H:=tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.log 2/d))
    filter_upwards [H] with N hN
    exact (div_le_iff₀ hd).mp hN |>.trans_eq (mul_comm _ _)
  filter_upwards [htH,hLow,eventually_gt_atTop 0,hlarge] with N hNH hNL hN hlog
  intro k hk
  have B := defect_avoid_bound w m A R a ha N k hN (by linarith [hk]) T
  have E (x : ℝ) (hx : 2*d≤x) :
      ENNReal.ofReal (Real.exp (-x*(N:ℝ)))≤ENNReal.ofReal (Real.exp (-(2*d)*(N:ℝ))) := by
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by gcongr))
  calc
    _ ≤ highVisitMass w m R (a/8) N T+wholeAvoidMass w m D N (a/2) T := B
    _ ≤ ENNReal.ofReal (Real.exp (-dH*(N:ℝ)))+ENNReal.ofReal (Real.exp (-dL*(N:ℝ))) := add_le_add hNH hNL
    _ ≤ ENNReal.ofReal (Real.exp (-(2*d)*(N:ℝ)))+ENNReal.ofReal (Real.exp (-(2*d)*(N:ℝ))) := add_le_add (E dH dH2) (E dL dL2)
    _ ≤ _ := by
      rw [←ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      rw [←two_mul,←Real.exp_log (by norm_num : (0:ℝ)<2),←Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
      exact Real.exp_le_exp.mpr (by nlinarith)

#print axioms actual_exponential_defect_avoidance
end
end KiwiLean.S0012
