import KiwiLean.S0012.SpineOffsetMarkov

/-! Annealed probability of too few visits along any fixed offset decays
exponentially in the number of blocks, uniformly in the offset. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section
variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

theorem offset_aversion_rate (w : Tree→ℝ) (hw : Measurable w) (hWp : ∀ T,0≤w T)
    (hwp : ∀ᵐ T ∂gw ν,0<w T) (hI : Integrable w (gw ν)) (hEW : ∫ T,w T ∂gw ν=1)
    (m : ℝ) (hm : 1<m) (hmean : offspringMean ν=ENNReal.ofReal m)
    (D : Set Tree) (hD : MeasurableSet D) (n s j : ℕ) (t r a : ℝ)
    (ht : 0<t) (ht' : t<1) (hr : 0<r) (_hr' : r<1)
    (hchoice : Real.log t*a=Real.log r/2)
    (hP : ∀ᵐ T ∂gw ν,∀ v,Legal T v→0<w (below T v))
    (hSum : ∀ᵐ T ∂gw ν,∀ v,Legal T v→∀ k,generationTestReal (below T v) k w=m^k*w (below T v))
    (hL2 : let Q:=spineLaw ν (fun U=>ENNReal.ofReal (w U))
      MemLp (tiltedBlocks w D n t j) 2 Q ∧ lpNorm (tiltedBlocks w D n t j) 2 Q≤r^j) :
    let Q:=spineLaw ν (fun U=>ENNReal.ofReal (w U))
    (∫⁻ T,offsetAvoidMass w m D n s j a T ∂Q)≤ENNReal.ofReal (Real.exp ((Real.log r/2)*(j:ℝ))) := by
  dsimp only at hL2 ⊢
  let Q:=spineLaw ν (fun U=>ENNReal.ofReal (w U))
  let : IsProbabilityMeasure Q:=spineLaw_probability ν _ hw.ennreal_ofReal (by
    rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hWp),hEW,ENNReal.ofReal_one])
  let f:=tiltedBlocks w D n t j
  have hf : Measurable f := measurable_tiltedBlocks w hw D hD n t j
  have hfp : ∀ T,0≤f T := tiltedBlocks_nonnegative w hWp D n t ht.le j
  have hpQ : ∀ᵐ T ∂Q,∀ v,Legal T v→0<w (below T v) :=
    (spineLaw_ae_iff ν _ hw.ennreal_ofReal (hwp.mono fun _ h=>(ENNReal.ofReal_pos.mpr h).ne') _).mpr hP
  have hsQ : ∀ᵐ T ∂Q,∀ v,Legal T v→∀ k,generationTestReal (below T v) k w=m^k*w (below T v) :=
    (spineLaw_ae_iff ν _ hw.ennreal_ofReal (hwp.mono fun _ h=>(ENNReal.ofReal_pos.mpr h).ne') _).mpr hSum
  let B:=ENNReal.ofReal (Real.exp (-Real.log t*a*(j:ℝ)))
  have H (T : Tree) (hp : ∀ v,Legal T v→0<w (below T v))
      (hs : ∀ v,Legal T v→∀ k,generationTestReal (below T v) k w=m^k*w (below T v)) :
      offsetAvoidMass w m D n s j a T≤B*ENNReal.ofReal (spineAverageReal w f s T) := by
    refine (offsetAvoidMass_bound w m D n s j a t ht ht' T).trans_eq ?_
    rw [literal_offset_tilt w hWp m (zero_lt_one.trans hm) D n s j t ht.le T hp hs]
  have hAE : ∀ᵐ T ∂Q,offsetAvoidMass w m D n s j a T≤B*ENNReal.ofReal (spineAverageReal w f s T) := by
    filter_upwards [hpQ,hsQ] using H
  have hAvgM : Measurable (fun T=>ENNReal.ofReal (spineAverageReal w f s T)) :=
    ((measurable_generationTestReal s (hw.mul hf)).div (measurable_generationTestReal s hw)).ennreal_ofReal
  have hMean : (∫⁻ T,ENNReal.ofReal (f T) ∂Q)≤ENNReal.ofReal (r^j) := by
    have H := real_L2_product_bound Q f (fun _=>1) hL2.1 (memLp_const 1)
    have hN : lpNorm (fun _ : Tree=>(1:ℝ)) 2 Q=1 := by simp
    rw [hN,mul_one] at H
    simp only [mul_one] at H
    have hi : Integrable f Q := hL2.1.integrable (by norm_num)
    rw [←ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hfp)]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (H.trans hL2.2))
  have hs : ∀ᵐ T ∂gw ν,generationTestReal T s w=m^s*w T := hSum.mono fun T h=>by simpa using h [] (legal_nil T) s
  calc
    _ ≤ ∫⁻ T,B*ENNReal.ofReal (spineAverageReal w f s T) ∂Q := lintegral_mono_ae hAE
    _ = B*∫⁻ T,ENNReal.ofReal (f T) ∂Q := by
      rw [lintegral_const_mul _ hAvgM,offset_tilt_integral ν w f hw hf hWp hwp hfp m (zero_lt_one.trans hm) hmean s hs]
    _ ≤ B*ENNReal.ofReal (r^j) := mul_le_mul_right hMean _
    _ = _ := by
      unfold B
      rw [←ENNReal.ofReal_mul (Real.exp_nonneg _),←Real.exp_log hr,←Real.exp_nat_mul,←Real.exp_add]
      congr 2
      rw [neg_mul, hchoice,Real.log_exp]
      ring

#print axioms offset_aversion_rate
end
end KiwiLean.S0012
