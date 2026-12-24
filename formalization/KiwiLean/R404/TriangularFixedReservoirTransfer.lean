import KiwiLean.R404.TriangularNormalizedProfiles

/-! R404 §9 endpoint: a fixed number of reservoirs at scale
⌊R/s⌋ gives a strictly positive limiting density, with the exact
floor and the literal finite open-cluster point probability. -/

noncomputable section

open Set Filter
open scoped ENNReal Topology

namespace KiwiLean.R404.Triangular

/-- The probability outcome of §9's construction. The scale ratio
and lower constant can depend on the limiting parameter x, but
not on R. For full positivity the geometric/analytic construction
must supply this at every x. -/
def FixedReservoirLowerBound (x : ℝ) : Prop :=
  ∃ (s C : ℝ), 0 < s ∧ 0 < C ∧ ∀ᶠ R : ℝ in atTop,
    C*(⌊R/s⌋₊ : ℝ)^(-(armExponent+volumeExponent)) ≤
      fullVolumeMass (nearCriticalProbability x R) ⌊R^volumeExponent⌋₊

theorem fixedReservoirLowerBound_of_reservoir_law {x A c C c' : ℝ} {k : ℕ}
    (hA : 0 < A) (hk : 0 < k) (hc : 0 < c) (hC : 0 < C) (hc' : 0 < c')
    (law : ∀ᶠ R : ℝ in atTop,
      let l := ⌊R/(A*(k:ℝ))^(1/volumeExponent)⌋₊
      c^k*(l:ℝ)^(-armExponent) * (C^k)⁻¹*c' /
        ((l:ℝ)^volumeExponent*Real.sqrt (k:ℝ)) ≤
      fullVolumeMass (nearCriticalProbability x R) ⌊R^volumeExponent⌋₊) :
    FixedReservoirLowerBound x := by
  let s := (A*(k:ℝ))^(1/volumeExponent)
  let D := c^k*(C^k)⁻¹*c'/Real.sqrt (k:ℝ)
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hs : 0 < s := by dsimp [s]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨s,D,hs,hD,?_⟩
  filter_upwards [eventually_ge_atTop s,law] with R hR h
  let l := ⌊R/s⌋₊
  have hR' : 0 < R := hs.trans_le hR
  have hl : 0 < (l:ℝ) := Nat.cast_pos.mpr (Nat.le_floor
    (by simpa only [one_mul,Nat.cast_one] using (le_div_iff₀ hs).mpr (by simpa only [one_mul] using hR)))
  change c^k * (l:ℝ)^(-armExponent) * (C^k)⁻¹*c' /
    ((l:ℝ)^volumeExponent*Real.sqrt (k:ℝ)) ≤ _ at h
  refine le_trans (le_of_eq ?_) h
  change D*(l:ℝ)^(-(armExponent+volumeExponent)) = _
  rw [show -(armExponent+volumeExponent) = -armExponent-volumeExponent by ring,
    Real.rpow_sub hl]
  dsimp [D]
  ring

theorem fixedReservoirLowerBound_scaled {x : ℝ} (h : FixedReservoirLowerBound x) :
    ∃ c > (0:ℝ), ∀ᶠ R : ℝ in atTop,
      c ≤ windowMassValue (nearCriticalProbability x R) R 0 ⌊R^volumeExponent⌋₊ := by
  obtain ⟨s,C,hs,hC,h⟩ := h
  let η := armExponent+volumeExponent
  have he : 0 ≤ η := by norm_num [η,armExponent,volumeExponent]
  refine ⟨C*s^η,mul_pos hC (Real.rpow_pos_of_pos hs _),?_⟩
  filter_upwards [eventually_ge_atTop s,h] with R hR hm
  let l := ⌊R/s⌋₊
  have hR0 : 0 < R := hs.trans_le hR
  have hl : 0 < (l:ℝ) := Nat.cast_pos.mpr (Nat.le_floor
    (by simpa only [one_mul,Nat.cast_one] using (le_div_iff₀ hs).mpr (by simpa only [one_mul] using hR)))
  have hlR : (l:ℝ) ≤ R/s := Nat.floor_le (by positivity)
  have mul_bound : (R/s)^(-η) ≤ (l:ℝ)^(-η) :=
    Real.rpow_le_rpow_of_nonpos hl hlR (neg_nonpos.mpr he)
  have a : C*s^η = R^η*(C*(R/s)^(-η)) := by
    rw [Real.div_rpow hR0.le hs.le,Real.rpow_neg hR0.le,Real.rpow_neg hs.le,div_inv_eq_mul]
    field_simp [(Real.rpow_pos_of_pos hR0 η).ne']
  change C*(l:ℝ)^(-η) ≤ _ at hm
  rw [windowMassValue,diff,Nat.cast_zero,add_zero,mul_one]
  change C*s^η ≤ R^η*fullVolumeMass (nearCriticalProbability x R) ⌊R^volumeExponent⌋₊
  rw [a]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left mul_bound hC.le).trans hm)
    (Real.rpow_nonneg hR0.le _)

theorem profile_positive_of_fixedReservoirLowerBound {x : ℝ} {f : ℝ → ℝ}
    (h : FixedReservoirLowerBound x) (hlimit : WindowPathLimit (constantNearCriticalPath x) f) :
    0 < f 1 := by
  obtain ⟨c,hc,hlower⟩ := fixedReservoirLowerBound_scaled h
  have hlim := (hlimit 0 (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<2)).tendsto_at
    (show (1:ℝ) ∈ Icc (1/2) 2 from ⟨by norm_num,by norm_num⟩)
  have hlim' : Tendsto (fun R : ℝ => windowMassValue (nearCriticalProbability x R) R 0
      ⌊R^volumeExponent⌋₊) atTop (𝓝 (iteratedDeriv 0 f 1)) := by
    simpa only [constantNearCriticalPath,nearCriticalPath,mul_one] using hlim
  have H := le_of_tendsto_of_tendsto tendsto_const_nhds hlim' hlower
  exact hc.trans_le (by simpa only [iteratedDeriv_zero] using H)

theorem parameterProfile_positive_of_fixedReservoirLowerBound {F : ℕ → ℝ → ℝ} {x : ℝ}
    (h : FixedReservoirLowerBound x) (hlimit : CardinalityWindowLimit F) : 0 < F 0 x := by
  obtain ⟨c,hc,hlower⟩ := fixedReservoirLowerBound_scaled h
  have hAcc := eventually_admissibleCardinalityParameters x
  have hlim : Tendsto (fun n => parameterCardinalityObservation 0 n x) atTop (𝓝 (F 0 x)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hlimit 0 {x} isCompact_singleton ε hε,hAcc] with n hh hacc
    obtain ⟨hn,p,rfl⟩ := hacc
    rw [parameterCardinalityObservation_eq 0 n hn p,Real.dist_eq]
    exact hh p (mem_singleton _)
  have h := le_of_tendsto_of_tendsto tendsto_const_nhds hlim (by
    filter_upwards [tendsto_cardinalityScale.eventually hlower] with n h
    simpa only [parameterCardinalityObservation,nearCriticalWindowObservation,mul_one] using h)
  exact hc.trans_le h

#print axioms fixedReservoirLowerBound_of_reservoir_law
#print axioms parameterProfile_positive_of_fixedReservoirLowerBound

end KiwiLean.R404.Triangular

