import KiwiLean.S0012.SpineCenteredNorm
import KiwiLean.S0012.SpineRankOne
import KiwiLean.S0012.SpineCutoffChoiceL2
import Mathlib.Tactic.Linarith

/-! Any bad set D of Q-mass <1 and bounded W support admits a strict
literal depth-spine contraction on functions restricted to D. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section
variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

theorem actual_strict_cutoff (w : Tree→ℝ) (hw : Measurable w) (hWp : ∀ T,0≤w T)
    (hwp : ∀ᵐ T ∂gw ν,0<w T) (hI : Integrable w (gw ν)) (hEW : ∫ T,w T ∂gw ν=1)
    (m : ℝ) (hm : 1<m) (hmean : offspringMean ν=ENNReal.ofReal m)
    (hSum : ∀ n,∀ᵐ T ∂gw ν,generationTestReal T n w=m^n*w T)
    (q : ℝ≥0∞) (hq : q<1) :
    let Q:=spineLaw ν (fun U=>ENNReal.ofReal (w U))
    ∃ ρ : ℝ, 0≤ρ ∧ ρ<1 ∧ ∀ (D : Set Tree), MeasurableSet D→∀ R : ℝ, 0≤R→(∀ T∈D,w T≤R)→Q D≤q→
      ∃ n : ℕ, 0<n ∧ ∀ f : Tree→ℝ, Measurable f→MemLp f 2 Q→
      MemLp (spineAverageReal w (D.indicator f) n) 2 Q ∧
        lpNorm (spineAverageReal w (D.indicator f) n) 2 Q≤ρ*lpNorm f 2 Q := by
  dsimp only
  let Q:=spineLaw ν (fun U=>ENNReal.ofReal (w U))
  let : IsProbabilityMeasure Q := spineLaw_probability ν _ hw.ennreal_ofReal (by
    rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hWp),hEW,ENNReal.ofReal_one])
  obtain ⟨K,hK⟩:=large_weight_cutoff Q w q hq
  let H : Set Tree := {T|w T≤(K:ℝ)}
  have hH : MeasurableSet H := measurableSet_le hw measurable_const
  have hHp : 0<Q H := bot_le.trans_lt hK
  let h := (Q.real H)⁻¹ • H.indicator (fun _=>(1:ℝ))
  obtain ⟨hh,hLp,hhmean,hhNorm⟩:=normalized_indicator Q H hH hHp
  let B:=Real.sqrt q.toReal
  let J:=(Real.sqrt (Q.real H))⁻¹
  have hqp : 0<Q.real H := ENNReal.toReal_pos hHp.ne' (measure_ne_top _ _)
  have hqRH : q.toReal<Q.real H := (ENNReal.toReal_lt_toReal (ne_top_of_lt hq) (measure_ne_top _ _)).mpr hK
  have hB : 0≤B := Real.sqrt_nonneg _
  have hJ : 0<J := inv_pos.mpr (Real.sqrt_pos.mpr hqp)
  have hBJ : B*J<1 := by
    change Real.sqrt q.toReal*(Real.sqrt (Q.real H))⁻¹<1
    rw [←div_eq_mul_inv,div_lt_one (Real.sqrt_pos.mpr hqp)]
    exact Real.sqrt_lt_sqrt ENNReal.toReal_nonneg hqRH
  let ε := (1-B*J)/(2*(1+B*J))
  have hε : 0<ε := div_pos (sub_pos.mpr hBJ) (by positivity)
  let ρ := B*J+ε*(1+B*J)
  have hρ : 0≤ρ := by dsimp [ρ]; positivity
  have hρ' : ρ<1 := by
    have Hpos : 0<1+B*J := by positivity
    have E : ε*(1+B*J)=(1-B*J)/2 := by unfold ε; field_simp [Hpos.ne']
    dsimp [ρ]; rw [E]; linarith
  refine ⟨ρ,hρ,hρ',?_⟩
  intro D hD R hR hBound hsmall
  let L:=max R (K:ℝ)
  obtain ⟨n,hn,hN⟩:=bounded_centered_spine_norm ν w hw hWp hwp m hm hSum L ε (hR.trans (le_max_left _ _)) hε
  refine ⟨n,hn,?_⟩
  intro f hf hfLp
  let g:=D.indicator f
  let c:=∫ T,g T ∂Q
  let z:=g-c • h
  have hg : Measurable g := hf.indicator hD
  have hgLp : MemLp g 2 Q := hfLp.indicator hD.nullMeasurableSet
  have hz : Measurable z := hg.sub (hh.const_smul c)
  have hzLp : MemLp z 2 Q := hgLp.sub (hLp.const_smul c)
  have hzSupport (T : Tree) (hT : L<w T) : z T=0 := by
    have notD : T∉D := fun ht=>not_lt_of_ge ((hBound T ht).trans (le_max_left _ _)) hT
    have notH : T∉H := by
      intro ht
      change w T≤(K:ℝ) at ht
      exact not_lt_of_ge (ht.trans (le_max_right _ _)) hT
    simp [z,g,h,notD,notH]
  have hzmean : ∫ T,z T ∂Q=0 := by
    change ∫ T,g T-c • h T ∂Q=0
    have hInt : Integrable (fun T=>c • h T) Q := (hLp.const_smul c).integrable (by norm_num)
    rw [integral_sub (hgLp.integrable (by norm_num)) hInt,integral_smul c h]
    change c-c*(∫ T,h T ∂Q)=0
    have hm : (∫ T,h T ∂Q)=1 := hhmean
    rw [hm,mul_one,sub_self]
  have hzDecay := hN z hz hzSupport hzLp hzmean
  have hhContr:=actual_spine_L2_contraction ν w h hw hh m (zero_lt_one.trans hm) n hmean hWp hwp (hSum n) hLp
  have hgContr:=actual_spine_L2_contraction ν w g hw hg m (zero_lt_one.trans hm) n hmean hWp hwp (hSum n) hgLp
  have hgB : lpNorm g 2 Q≤lpNorm f 2 Q := by
    rw [←toReal_eLpNorm,←toReal_eLpNorm]
    exact (ENNReal.toReal_le_toReal hgLp.eLpNorm_ne_top hfLp.eLpNorm_ne_top).mpr (eLpNorm_indicator_le f hD.nullMeasurableSet)
  have hc : |c| ≤ B*lpNorm f 2 Q :=
    (real_L2_cutoff_mean Q D hD f hfLp).trans (mul_le_mul_of_nonneg_right
      (Real.sqrt_le_sqrt ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (ne_top_of_lt hq)).mpr hsmall)) lpNorm_nonneg)
  exact ⟨hgContr.1,spine_real_rankone_norm Q w g h n c (lpNorm f 2 Q) J B ε hJ.le hε.le hgLp hLp hzDecay.1 hgB hhNorm.le hc hhContr.2 hzDecay.2⟩

#print axioms actual_strict_cutoff
end
end KiwiLean.S0012
