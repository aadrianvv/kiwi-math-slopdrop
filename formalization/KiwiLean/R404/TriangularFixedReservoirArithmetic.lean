import KiwiLean.R404.TriangularFixedReservoirTransfer

/-! R404 §§8–9: exact floor-scale arithmetic for fixed k and R→∞.
A sufficiently large fixed k also brings the actual parameter into
the required 3/4-scale window of each reservoir. -/

noncomputable section

open Set Filter
open scoped ENNReal Topology

namespace KiwiLean.R404.Triangular

theorem tendsto_nat_floor_div_self :
    Tendsto (fun x : ℝ => (⌊x⌋₊:ℝ)/x) atTop (𝓝 (1:ℝ)) := by
  have lo : Tendsto (fun x : ℝ => 1-x⁻¹) atTop (𝓝 (1:ℝ)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_inv_atTop_zero
  have L : ∀ᶠ x : ℝ in atTop, 1-x⁻¹ ≤ (⌊x⌋₊:ℝ)/x := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    have H : (x-1)/x ≤ (⌊x⌋₊:ℝ)/x :=
      div_le_div_of_nonneg_right (by linarith only [Nat.lt_floor_add_one x]) hx.le
    have E : (x-1)/x = 1-x⁻¹ := by rw [sub_div,div_self hx.ne',one_div]
    rwa [E] at H
  have U : ∀ᶠ x : ℝ in atTop, (⌊x⌋₊:ℝ)/x ≤ 1 := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    exact (div_le_one hx).mpr (Nat.floor_le hx.le)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo tendsto_const_nhds L U

theorem reservoirFloor_ratio_tendsto {s : ℝ} (hs : 0 < s) :
    Tendsto (fun R : ℝ => (⌊R/s⌋₊:ℝ)/R) atTop (𝓝 s⁻¹) := by
  have h : Tendsto (fun R : ℝ => R/s) atTop atTop := by
    simpa only [div_eq_mul_inv,id_eq] using tendsto_id.atTop_mul_const (inv_pos.mpr hs)
  have H := ((tendsto_nat_floor_div_self.comp h).mul_const s⁻¹)
  have H' : Tendsto (fun R : ℝ => (((⌊R/s⌋₊:ℕ):ℝ)/(R/s))*s⁻¹) atTop (𝓝 s⁻¹) := by
    simpa only [Function.comp_apply,one_mul] using H
  refine H'.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  field_simp [hs.ne',hR.ne']

theorem reservoirTarget_ratio_tendsto {s : ℝ} (hs : 0 < s) :
    Tendsto (fun R : ℝ => (⌊R^volumeExponent⌋₊:ℝ)/((⌊R/s⌋₊:ℝ)^volumeExponent))
      atTop (𝓝 (s^volumeExponent)) := by
  have hd : 0 < volumeExponent := by norm_num [volumeExponent]
  have hNum : Tendsto (fun R : ℝ => (⌊R^volumeExponent⌋₊:ℝ)/(R^volumeExponent))
      atTop (𝓝 (1:ℝ)) := tendsto_nat_floor_div_self.comp (tendsto_rpow_atTop hd)
  have hPow : ContinuousAt (fun x : ℝ => x^volumeExponent) s⁻¹ :=
    Real.continuousAt_rpow_const _ _ (Or.inl (inv_ne_zero hs.ne'))
  have hDen : Tendsto (fun R : ℝ => ((⌊R/s⌋₊:ℝ)^volumeExponent)/(R^volumeExponent)) atTop
      (𝓝 ((s⁻¹)^volumeExponent)) := by
    refine (hPow.tendsto.comp (reservoirFloor_ratio_tendsto hs)).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    change ((⌊R/s⌋₊:ℝ)/R)^volumeExponent = _
    exact Real.div_rpow (Nat.cast_nonneg _) hR.le _
  have H := hNum.div hDen (Real.rpow_pos_of_pos (inv_pos.mpr hs) _).ne'
  change Tendsto (fun R : ℝ => ((⌊R^volumeExponent⌋₊:ℕ):ℝ)/(R^volumeExponent) /
        (((⌊R/s⌋₊:ℕ):ℝ)^volumeExponent/(R^volumeExponent))) atTop
          (𝓝 (1 / (s⁻¹)^volumeExponent)) at H
  rw [Real.inv_rpow hs.le,one_div,inv_inv] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  exact div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hR _).ne' _ _

theorem eventually_local_nearCritical_at_reservoirScale {x s : ℝ} (hs : 0 < s)
    (hx : |x| ≤ s^(3/4:ℝ)) :
    ∀ᶠ R : ℝ in atTop,
      |(nearCriticalProbability x R:ℝ)-1/2| *(⌊R/s⌋₊:ℝ)^(3/4:ℝ) ≤ 1 := by
  filter_upwards [eventually_gt_atTop (0:ℝ),(constantNearCriticalPath x).parameter_eq] with R hR he
  change (nearCriticalProbability x R:ℝ) = 1/2+x*R^(-(3/4:ℝ)) at he
  rw [he,add_sub_cancel_left,abs_mul,abs_of_nonneg (Real.rpow_nonneg hR.le _)]
  have hFloor : (⌊R/s⌋₊:ℝ) ≤ R/s := Nat.floor_le (div_nonneg hR.le hs.le)
  calc
    _ ≤ |x| *R^(-(3/4:ℝ))*(R/s)^(3/4:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hFloor (by norm_num)) (by positivity)
    _ = |x|/s^(3/4:ℝ) := by
      rw [Real.div_rpow hR.le hs.le,Real.rpow_neg hR.le]
      field_simp [(Real.rpow_pos_of_pos hR (3/4:ℝ)).ne',(Real.rpow_pos_of_pos hs (3/4:ℝ)).ne']
    _ ≤ 1 := (div_le_one (Real.rpow_pos_of_pos hs _)).mpr hx

theorem eventually_fixed_reservoir_scaling (x A : ℝ) (hA : 0 < A) :
    ∀ᶠ k : ℕ in atTop,
      let s := (A*(k:ℝ))^(1/volumeExponent)
      (∀ᶠ R : ℝ in atTop, |(nearCriticalProbability x R:ℝ)-1/2| *(⌊R/s⌋₊:ℝ)^(3/4:ℝ) ≤ 1) ∧
      Tendsto (fun R : ℝ => (⌊R^volumeExponent⌋₊:ℝ)/((⌊R/s⌋₊:ℝ)^volumeExponent))
        atTop (𝓝 (A*(k:ℝ))) := by
  let s (k : ℕ) := (A*(k:ℝ))^(1/volumeExponent)
  have H₀ : Tendsto (fun k : ℕ => A*(k:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hA
  have Hs : Tendsto s atTop atTop := (tendsto_rpow_atTop (by norm_num [volumeExponent])).comp H₀
  have H := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp Hs
  filter_upwards [H.eventually (eventually_ge_atTop |x|),eventually_gt_atTop (0:ℕ)] with k hX hk
  have hs : 0 < s k := by dsimp [s]; positivity
  have hNorm : (s k)^volumeExponent = A*(k:ℝ) := by
    dsimp [s]
    rw [← Real.rpow_mul (by positivity),div_mul_cancel₀ _ (by norm_num [volumeExponent]),Real.rpow_one]
  refine ⟨eventually_local_nearCritical_at_reservoirScale hs hX,?_⟩
  have Hratio := reservoirTarget_ratio_tendsto hs
  exact (congrArg (fun z => Tendsto (fun R : ℝ =>
    (⌊R^volumeExponent⌋₊:ℝ)/((⌊R/s k⌋₊:ℝ)^volumeExponent)) atTop (𝓝 z)) hNorm).mp Hratio

theorem reservoirFloor_tendsto_atTop {s : ℝ} (hs : 0 < s) :
    Tendsto (fun R : ℝ => ⌊R/s⌋₊) atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  filter_upwards [eventually_ge_atTop ((N:ℝ)*s)] with R hR
  exact Nat.le_floor ((le_div_iff₀ hs).mpr hR)

#print axioms eventually_fixed_reservoir_scaling

end KiwiLean.R404.Triangular

