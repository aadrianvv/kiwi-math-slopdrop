import KiwiLean.R403Geometry
import KiwiLean.ThirdParty.HoBrunnMinkowski.BrunnMinkowski
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # R403 §6: from first variation to midpoint equality

Transport the checked coordinate Brunn–Minkowski inequality to an
arbitrary additive Haar measure. A one-sided first-variation estimate
then suffices for equality in the midpoint inequality for K and -K.
This step uses no equality-case theorem.
-/
set_option autoImplicit false

open MeasureTheory Measure Set Module
open scoped ENNReal Pointwise

noncomputable section
namespace KiwiLean.R403

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def halfSum (A B : Set E) : Set E := (1/2:ℝ) • (A + B)

theorem isCompact_halfSum {A B : Set E} (hA : IsCompact A) (hB : IsCompact B) :
    IsCompact (halfSum A B) := (hA.add hB).smul _

theorem mem_halfSum {A B : Set E} {x y : E} (hx : x ∈ A) (hy : y ∈ B) :
    (1/2:ℝ) • (x+y) ∈ halfSum A B := ⟨x+y,⟨x,hx,y,hy,rfl⟩,rfl⟩

omit [NormedSpace ℝ E] in
theorem body_volume_pos [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsOpenPosMeasure] {K : Set E} (hi : (interior K).Nonempty)
    (hf : μ K ≠ ⊤) : 0 < μ.real K :=
  ENNReal.toReal_pos ((isOpen_interior.measure_pos μ hi).trans_le
    (measure_mono interior_subset)).ne' hf

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddHaarMeasure] {A B K : Set E}

def volumeRoot (A : Set E) : ℝ := μ.real A ^ (finrank ℝ E : ℝ)⁻¹

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem volumeRoot_nonneg (A : Set E) : 0 ≤ volumeRoot μ A :=
  Real.rpow_nonneg measureReal_nonneg _

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem volumeRoot_pow (hd : 0 < finrank ℝ E) (A : Set E) :
    volumeRoot μ A ^ finrank ℝ E = μ.real A :=
  Real.rpow_inv_natCast_pow measureReal_nonneg hd.ne'

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem volumeRoot_mono (h : A ⊆ B) (hf : μ B ≠ ⊤) :
    volumeRoot μ A ≤ volumeRoot μ B :=
  Real.rpow_le_rpow measureReal_nonneg (measureReal_mono h hf) (by positivity)

theorem volumeRoot_smul (hd : 0 < finrank ℝ E) {r : ℝ} (hr : 0 ≤ r) (A : Set E) :
    volumeRoot μ (r • A) = r * volumeRoot μ A := by
  unfold volumeRoot Measure.real
  rw [Measure.addHaar_smul,abs_of_nonneg (pow_nonneg hr _),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _),Real.mul_rpow (pow_nonneg hr _) ENNReal.toReal_nonneg,
    Real.pow_rpow_inv_natCast hr hd.ne']

/-- Brunn–Minkowski on compact sets in any positive dimensional normed
space with any Haar normalization, using the checked coordinate proof. -/
theorem volumeRoot_add (hd : 0 < finrank ℝ E) (hA : IsCompact A) (hB : IsCompact B)
    (ha : A.Nonempty) (hb : B.Nonempty) :
    volumeRoot μ A + volumeRoot μ B ≤ volumeRoot μ (A+B) := by
  obtain ⟨d,hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let F := Fin (d+1) → ℝ
  let e : E ≃L[ℝ] F :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hd']; exact (Module.finrank_fin_fun ℝ).symm)
  let ν := μ.map e
  let _ : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map μ
  let c := addHaarScalarFactor ν volume
  let q := ((d:ℝ)+1)⁻¹
  have he (S : Set E) : volumeRoot μ S = (c:ℝ)^q * (volume.real (e '' S))^q := by
    have himg : μ S = ν (e '' S) := by
      have emb : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
      unfold ν
      rw [emb.map_apply μ,preimage_image_eq _ e.injective]
    have hν : ν = c • volume := isAddLeftInvariant_eq_smul _ _
    unfold volumeRoot Measure.real
    rw [hd',Nat.cast_succ,himg,hν,Measure.smul_apply,ENNReal.toReal_smul]
    exact Real.mul_rpow c.coe_nonneg ENNReal.toReal_nonneg
  have hcA := hA.image e.continuous
  have hcB := hB.image e.continuous
  have h := KiwiLean.ThirdParty.HoBrunnMinkowski.brunn_minkowski
    (ha.image e) hcA.measurableSet (hb.image e) hcB.measurableSet (hcA.add hcB).measurableSet
  have hq : 0 ≤ q := by unfold q; positivity
  have h' := ENNReal.toReal_mono
    (ENNReal.rpow_ne_top_of_nonneg hq (hcA.add hcB).measure_ne_top) h
  rw [ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg hq hcA.measure_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg hq hcB.measure_ne_top),← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow,← ENNReal.toReal_rpow] at h'
  rw [he,he,he,Set.image_add,← mul_add]
  exact mul_le_mul_of_nonneg_left h' (Real.rpow_nonneg c.coe_nonneg _)

theorem volumeRoot_halfSum (hd : 0 < finrank ℝ E) (hA : IsCompact A) (hB : IsCompact B)
    (ha : A.Nonempty) (hb : B.Nonempty) :
    (volumeRoot μ A + volumeRoot μ B)/2 ≤ volumeRoot μ (halfSum A B) := by
  rw [halfSum,volumeRoot_smul μ hd (by norm_num)]
  linarith [volumeRoot_add μ hd hA hB ha hb]

/-- A positive midpoint defect would give a strictly positive linear
increase along every initial part of the segment. -/
theorem halfSum_eq_of_variation (hd : 0 < finrank ℝ E) (hK : IsCompact K)
    (hc : Convex ℝ K) (hi : (interior K).Nonempty)
    (hv : ∀ ε : ℝ, 0 < ε → ∃ t : ℝ, 0 < t ∧ t ≤ 1/2 ∧
      μ.real ((1-t) • K + t • (-K)) ≤ μ.real K + ε*t) :
    μ.real (halfSum K (-K)) = μ.real K := by
  let D := halfSum K (-K)
  have hn := hi.mono interior_subset
  have hm : D.Nonempty := (hn.add hn.neg).smul_set
  have hD : IsCompact D := isCompact_halfSum hK hK.neg
  have ha : 0 < volumeRoot μ K :=
    Real.rpow_pos_of_pos (body_volume_pos μ hi hK.measure_ne_top) _
  have hlow : volumeRoot μ K ≤ volumeRoot μ D := by
    have h := volumeRoot_halfSum μ hd hK hK.neg hn hn.neg
    have he : volumeRoot μ (-K) = volumeRoot μ K := by
      unfold volumeRoot Measure.real
      rw [Measure.measure_neg]
    rw [he] at h
    unfold D
    linarith
  suffices hh : volumeRoot μ D = volumeRoot μ K by
    rw [← volumeRoot_pow μ hd,← volumeRoot_pow μ hd K,hh]
  refine le_antisymm (le_of_not_gt fun h => ?_) hlow
  let a := volumeRoot μ K
  let k := finrank ℝ E - 1
  let Δ := volumeRoot μ D - a
  have hp : 0 < Δ := sub_pos.mpr h
  have hε : 0 < Δ * a^k := mul_pos hp (pow_pos ha _)
  obtain ⟨t,ht,ht',htv⟩ := hv _ hε
  let T := (1-t) • K + t • (-K)
  have h₁ : 0 ≤ 1-2*t := by linarith
  have h₂ : 0 ≤ 2*t := by positivity
  have hset : (1-2*t) • K + (2*t) • D = T := by
    unfold D halfSum T
    rw [smul_smul,show 2*t*(1/2) = t by ring,smul_add,← add_assoc,← hc.add_smul h₁ ht.le,
      show 1 - 2*t + t = 1-t by ring]
  have hb : a + 2*t*Δ ≤ volumeRoot μ T := by
    have hbm := volumeRoot_add μ hd (hK.smul (1-2*t)) (hD.smul (2*t)) hn.smul_set hm.smul_set
    rw [hset, volumeRoot_smul μ hd h₁,volumeRoot_smul μ hd h₂] at hbm
    unfold Δ a
    linarith
  have hk : k+1 = finrank ℝ E := Nat.sub_add_cancel hd
  have ha' : a ≤ volumeRoot μ T := le_trans
    (le_add_of_nonneg_right (mul_nonneg h₂ hp.le)) hb
  have hpow : a^k ≤ volumeRoot μ T ^ k := pow_le_pow_left₀ ha.le ha' _
  have hstrict : μ.real K + (Δ * a^k) * t < μ.real T := by
    calc
      _ = a * a^k + (Δ * a^k) * t := by
        rw [← pow_succ',hk,volumeRoot_pow μ hd]
      _ < (a + 2*t*Δ) * a^k := by nlinarith only [mul_pos hε ht]
      _ ≤ volumeRoot μ T * volumeRoot μ T ^ k :=
        mul_le_mul hb hpow (pow_nonneg ha.le _) (volumeRoot_nonneg μ T)
      _ = _ := by rw [← pow_succ',hk,volumeRoot_pow μ hd]
  exact hstrict.not_ge htv

end KiwiLean.R403
end

