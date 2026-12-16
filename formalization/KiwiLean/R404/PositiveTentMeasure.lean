import KiwiLean.R404.TriangularFullVagueLimit
import KiwiLean.R404.DensityUniqueness
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Compact tent tests determine locally finite measures on the
strictly positive volume axis. The difference of two concentric tents
approximates the indicator of a closed interval, including singletons. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal Topology CompactlySupported

namespace KiwiLean.R404.Triangular

def positiveStrip (a b : ℝ) : Set PositiveScaledVolume :=
  Subtype.val ⁻¹' Icc a b

theorem isCompact_positiveStrip {a b : ℝ} (ha : 0 < a) : IsCompact (positiveStrip a b) := by
  apply Subtype.isCompact_iff.mpr
  have E : Subtype.val '' positiveStrip a b = Icc a b := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact hx
    · intro x hx
      exact ⟨⟨x,ha.trans_le hx.1⟩,hx,rfl⟩
  rw [E]
  exact isCompact_Icc

theorem hasCompactSupport_positiveTent {c r : ℝ} (h : 0 < c-r) :
    HasCompactSupport (fun x : PositiveScaledVolume => tent c r x.val) := by
  refine (isCompact_positiveStrip (b := c+r) h).of_isClosed_subset isClosed_closure (closure_minimal ?_
    (isClosed_Icc.preimage continuous_subtype_val))
  intro x hx
  have H : dist (x:ℝ) c < r := by
    by_contra! hdist
    exact hx (by simp [tent,max_eq_left (sub_nonpos.mpr hdist)])
  rw [Real.dist_eq,abs_lt] at H
  exact ⟨by linarith only [H.1],by linarith only [H.2]⟩

private theorem integral_positiveTent_integrable (μ : Measure PositiveScaledVolume)
    [IsLocallyFiniteMeasure μ] {c r : ℝ} (h : 0 < c-r) :
    Integrable (fun x : PositiveScaledVolume => tent c r x.val) μ :=
  ((tent_lipschitz c r).continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (hasCompactSupport_positiveTent h)

theorem positiveMeasures_ext_of_tents (μ ν : Measure PositiveScaledVolume)
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (h : ∀ c r : ℝ, 0 < r → 0 < c-r →
      (∫ x : PositiveScaledVolume, tent c r x.val ∂μ) =
        ∫ x : PositiveScaledVolume, tent c r x.val ∂ν) : μ = ν := by
  have hFin (ξ : Measure PositiveScaledVolume) [IsLocallyFiniteMeasure ξ]
      (a b : PositiveScaledVolume) : ξ (Icc a b) ≠ ⊤ :=
    (isCompact_positiveStrip (a := a.val) (b := b.val) a.property).measure_lt_top.ne
  apply μ.ext_of_Icc' ν (fun {a b} _ => hFin μ a b)
  intro a b hab
  let c := (a.val+b.val)/2
  let r := (b.val-a.val)/2
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr (show a.val ≤ b.val from hab)) (by norm_num)
  have hcL : c-r = a.val := by dsimp [c,r]; ring
  have hcR : c+r = b.val := by dsimp [c,r]; ring
  have ha : 0 < a.val := a.property
  let e (i : ℕ) := (a.val/2)*((i:ℝ)+1)⁻¹
  have hep (i : ℕ) : 0 < e i := by dsimp [e]; positivity
  have heb (i : ℕ) : e i ≤ a.val/2 := by
    have H : ((i:ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) i])
    simpa only [e,mul_one] using mul_le_mul_of_nonneg_left H (div_nonneg ha.le (by norm_num))

  have hel : Tendsto e atTop (𝓝 0) := by
    have H : Tendsto (fun i : ℕ => (i:ℝ)+1) atTop atTop :=
      tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    have J : Tendsto (fun i : ℕ => ((i:ℝ)+1)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp H
    simpa only [mul_zero] using J.const_mul (a.val/2)
  have hc (i : ℕ) : 0 < c-(r+e i) := by linarith only [hcL,heb i,ha]
  let S := positiveStrip (a.val/2) (b.val+a.val/2)
  have hS : IsCompact S := isCompact_positiveStrip (half_pos ha)
  have hSm : MeasurableSet S := measurableSet_Icc.preimage continuous_subtype_val.measurable
  let g (i : ℕ) (x : PositiveScaledVolume) :=
    (tent c (r+e i) x.val - tent c r x.val)/(e i)
  have gCont (i : ℕ) : Continuous (g i) :=
    (((tent_lipschitz c (r+e i)).continuous.comp continuous_subtype_val).sub
      ((tent_lipschitz c r).continuous.comp continuous_subtype_val)).div_const _
  have gBound (i : ℕ) (x : PositiveScaledVolume) : 0 ≤ g i x ∧ g i x ≤ 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr (max_le_max le_rfl (by linarith only [hep i]))) (hep i).le
    · change (max 0 (r+e i-dist x.val c) - max 0 (r-dist x.val c))/(e i) ≤ 1
      apply (div_le_iff₀ (hep i)).mpr
      rw [one_mul,sub_le_iff_le_add]
      apply max_le
      · exact add_nonneg (hep i).le (le_max_left ..)
      · linarith only [le_max_right 0 (r-dist x.val c)]
  have gZero (i : ℕ) (x : PositiveScaledVolume) (hx : x ∉ S) : g i x = 0 := by
    have hd : r+e i ≤ dist x.val c := by
      by_contra! H
      rw [Real.dist_eq,abs_lt] at H
      exact hx ⟨by linarith only [H.1,hcL,heb i],by linarith only [H.2,hcR,heb i]⟩
    have hd' : r ≤ dist x.val c := (le_add_of_nonneg_right (hep i).le).trans hd
    simp [g,tent,max_eq_left (sub_nonpos.mpr hd),max_eq_left (sub_nonpos.mpr hd')]
  have gLim (x : PositiveScaledVolume) :
      Tendsto (fun i => g i x) atTop (𝓝 ((Icc a b).indicator (fun _ => (1:ℝ)) x)) := by
    by_cases hx : x ∈ Icc a b
    · have hD : dist x.val c ≤ r := by
        rw [Real.dist_eq,abs_le]
        exact ⟨by linarith only [show a.val ≤ x.val from hx.1,hcL],
          by linarith only [show x.val ≤ b.val from hx.2,hcR]⟩
      have hD' (i : ℕ) : dist x.val c ≤ r+e i := hD.trans (le_add_of_nonneg_right (hep i).le)
      rw [indicator_of_mem hx]
      refine tendsto_const_nhds.congr (fun i => ?_)
      simp only [g,tent,max_eq_right (sub_nonneg.mpr (hD' i)),max_eq_right (sub_nonneg.mpr hD)]
      rw [show r+e i-dist x.val c - (r-dist x.val c) = e i by ring,div_self (hep i).ne']
    · have hd : r < dist x.val c := by
        by_contra! H
        rw [Real.dist_eq,abs_le] at H
        exact hx ⟨show a.val ≤ x.val by linarith only [H.1,hcL],
          show x.val ≤ b.val by linarith only [H.2,hcR]⟩
      rw [indicator_of_notMem hx]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hel.eventually_lt_const (sub_pos.mpr hd)] with i hi
      have hdi : r+e i ≤ dist x.val c := by linarith only [hi]
      simp [g,tent,max_eq_left (sub_nonpos.mpr hdi),max_eq_left (sub_nonpos.mpr hd.le)]
  have integralLimit (ξ : Measure PositiveScaledVolume) [IsLocallyFiniteMeasure ξ] :
      Tendsto (fun i => ∫ x, g i x ∂ξ) atTop (𝓝 (ξ.real (Icc a b))) := by
    have integrable : Integrable (S.indicator (fun _ => (1:ℝ))) ξ :=
      (integrable_indicator_iff hSm).2 (integrableOn_const (hS.measure_lt_top.ne))
    have L := tendsto_integral_filter_of_dominated_convergence _ (μ := ξ)
      (Eventually.of_forall fun i => (gCont i).aestronglyMeasurable)
      (Eventually.of_forall fun i => Eventually.of_forall (fun x => show ‖g i x‖ ≤ S.indicator (fun _ => (1:ℝ)) x from by
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg (gBound i x).1]
          exact (gBound i x).2
        · rw [gZero i x hx,indicator_of_notMem hx,norm_zero]))
      integrable (Eventually.of_forall gLim)
    rwa [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,mul_one] at L
  have eq (i : ℕ) : (∫ x, g i x ∂μ) = ∫ x, g i x ∂ν := by
    have inner : (∫ x : PositiveScaledVolume, tent c r x.val ∂μ) =
        ∫ x : PositiveScaledVolume, tent c r x.val ∂ν := by
      by_cases hr0 : r = 0
      · simp [hr0,tent]
      · exact h c r (lt_of_le_of_ne hr (Ne.symm hr0)) (hcL.symm ▸ ha)
    have outer := h c (r+e i) (add_pos_of_nonneg_of_pos hr (hep i)) (hc i)
    simp only [g,integral_div,
      integral_sub (integral_positiveTent_integrable μ (hc i)) (integral_positiveTent_integrable μ (hcL.symm ▸ ha)),
      integral_sub (integral_positiveTent_integrable ν (hc i)) (integral_positiveTent_integrable ν (hcL.symm ▸ ha)),
      inner,outer]
  have H := tendsto_nhds_unique (integralLimit μ) ((integralLimit ν).congr (fun i => (eq i).symm))
  exact (ENNReal.toReal_eq_toReal_iff' (hFin μ a b) (hFin ν a b)).mp H

#print axioms positiveMeasures_ext_of_tents

end KiwiLean.R404.Triangular

