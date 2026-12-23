import KiwiLean.S0012.SpineHighVisit
import KiwiLean.S0012.SpinePowerMoments
import KiwiLean.S0012.SpineInnovationLaw
import KiwiLean.S0012.SpineCutoffChoice

/-! Literal annealed exponential high-W visit bound for actual
limit-uniform paths on finite-power Galton-Watson trees. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section
variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

theorem innovation_scaled_power_finite (w : Tree→ℝ) (hw : Measurable w) (hWp : ∀ T,0≤w T)
    (hI : Integrable w (gw ν)) (hEW : ∫ T,w T ∂gw ν=1)
    (m η : ℝ) (hm : 0<m) (hη : 0<η) (hη' : η≤1)
    (hK : (∫⁻ k,ENNReal.ofReal ((k:ℝ)^(1+η)) ∂ν)≠∞) :
    (∫⁻ s,ENNReal.ofReal ((s/m)^η) ∂innovationLaw ν w (ENNReal.ofReal m))≠∞ := by
  let P := innovationLaw ν w (ENNReal.ofReal m)
  have H : (∫⁻ s,ENNReal.ofReal (s^η) ∂P)≠∞ := by
    unfold P
    rw [innovationLaw_lintegral ν w hw _ (fun s=>ENNReal.ofReal (s^η)) (measurable_id.pow_const _).ennreal_ofReal]
    exact innovation_power_finite ν w hw hWp hI hEW η hη hη' _ (ENNReal.ofReal_pos.mpr hm).ne' hK
  have E : ∀ᵐ s ∂P,ENNReal.ofReal ((s/m)^η)=
      ENNReal.ofReal ((m^η)⁻¹)*ENNReal.ofReal (s^η) := by
    filter_upwards [innovationLaw_nonnegative ν w hw hWp (ENNReal.ofReal m)] with s hs
    rw [Real.div_rpow hs hm.le,div_eq_mul_inv,ENNReal.ofReal_mul (Real.rpow_nonneg hs _),mul_comm]
  change (∫⁻ s,ENNReal.ofReal ((s/m)^η) ∂P)≠∞
  have hf : Measurable (fun s : ℝ=>ENNReal.ofReal (s^η)) := (measurable_id.pow_const _).ennreal_ofReal
  rw [lintegral_congr_ae E,lintegral_const_mul _ hf]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top H

theorem actual_high_visits_exp (w : Tree→ℝ) (hw : Measurable w) (hWp : ∀ T,0≤w T)
    (hwp : ∀ᵐ T ∂gw ν,0<w T) (hI : Integrable w (gw ν)) (hEW : ∫ T,w T ∂gw ν=1)
    (m η u : ℝ) (hm : 1<m) (hη : 0<η) (hη' : η≤1) (hu : 0<u)
    (hmean : offspringMean ν=ENNReal.ofReal m)
    (hK : (∫⁻ k,ENNReal.ofReal ((k:ℝ)^(1+η)) ∂ν)≠∞)
    (hW : (∫⁻ T,ENNReal.ofReal ((w T)^(1+η)) ∂gw ν)≠∞)
    (hSmooth : ∀ᵐ T ∂gw ν,∀ v,Legal T v→m*w (below T v)=∑ i∈Finset.range (T v),w (below T (v++[i]))) :
    ∃ R>0, ∃ c>0, ∀ n : ℕ,
    ∫⁻ T,highVisitMass w m R u n T ∂spineLaw ν (fun U=>ENNReal.ofReal (w U))≤
      ENNReal.ofReal (2*Real.exp (-c*(n:ℝ))) := by
  let b := (m+1)/2
  have hb : 1<b := by dsimp [b]; linarith
  have hbm : b<m := by dsimp [b]; linarith
  have mp : 0<m := zero_lt_one.trans hm
  let Q:=spineLaw ν (fun U=>ENNReal.ofReal (w U))
  let P:=innovationLaw ν w (ENNReal.ofReal m)
  have hI0 : (∫⁻ T,ENNReal.ofReal (w T) ∂gw ν)=1 := by
    rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hWp),hEW,ENNReal.ofReal_one]
  let : IsProbabilityMeasure Q := spineLaw_probability ν _ hw.ennreal_ofReal hI0
  let : IsProbabilityMeasure P := innovationLaw_probability ν w hw _ (ENNReal.ofReal_pos.mpr mp).ne' ENNReal.ofReal_ne_top hmean
  have hX : (∫⁻ T,ENNReal.ofReal ((w T)^η) ∂Q)≠∞ := by
    unfold Q
    rw [spine_start_power ν w hw hWp η hη]
    exact hW
  have hY := innovation_scaled_power_finite ν w hw hWp hI hEW m η mp hη hη' hK
  have hYpos : ∀ᵐ s ∂P,0≤s/m := (innovationLaw_nonnegative ν w hw hWp _).mono fun _ hs=>div_nonneg hs mp.le
  obtain ⟨k,hXb,hYb⟩:=common_charge_cutoff Q P w (fun s:ℝ=>s/m) hw (measurable_id.div_const m)
    (ae_of_all _ hWp) hYpos b η u hb hη hu hX hY
  let θ:=η*Real.log b
  let A : ℝ := ((k+1:ℕ):ℝ)
  let R:=A/(1-b/m)
  have hθ : 0<θ := mul_pos hη (Real.log_pos hb)
  have hd : 0<1-b/m := sub_pos.mpr ((div_lt_one mp).mpr hbm)
  have hR : 0<R := div_pos (by dsimp [A]; positivity) hd
  have eA : (1-b/m)*R=A := by dsimp [R]; field_simp [hd.ne']
  let c:=θ*u/2
  have hc : 0<c := by dsimp [c]; positivity
  refine ⟨R,hR,c,hc,fun n=>?_⟩
  have HQ : (∫⁻ T,chargeExp b ((1-b/m)*R) θ (w T) ∂Q)≤2 := by rw [eA]; exact hXb
  have HP : innovationMoment ν w (ENNReal.ofReal m) (fun s=>chargeExp b ((1-b/m)*R) θ (s/m))≤ENNReal.ofReal (Real.exp c) := by
    have hg : Measurable (fun s : ℝ=>chargeExp b A θ (s/m)) := (measurable_chargeExp b A θ).comp (measurable_id.div_const m)
    rw [eA,←innovationLaw_lintegral ν w hw _ _ hg]
    exact hYb
  have H := highVisitMass_expected ν w hw hWp hwp m b R θ u hm hb hbm hR hθ hSmooth n
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-θ*u*((n+1:ℕ):ℝ)))*((∫⁻ T,chargeExp b ((1-b/m)*R) θ (w T) ∂Q)*
        (innovationMoment ν w (ENNReal.ofReal m) (fun s=>chargeExp b ((1-b/m)*R) θ (s/m)))^n) := H
    _ ≤ ENNReal.ofReal (Real.exp (-θ*u*((n+1:ℕ):ℝ)))*(2*(ENNReal.ofReal (Real.exp c))^n) := by gcongr
    _ ≤ _ := by
      rw [←ENNReal.ofReal_pow (Real.exp_nonneg _),←Real.exp_nat_mul,←ENNReal.ofReal_ofNat (n:=2),
        ←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),←ENNReal.ofReal_mul (Real.exp_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      rw [←mul_assoc,mul_comm (Real.exp _) (2:ℝ),mul_assoc,←Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      push_cast
      dsimp [c]
      nlinarith [mul_pos hθ hu]

#print axioms actual_high_visits_exp
end
end KiwiLean.S0012
