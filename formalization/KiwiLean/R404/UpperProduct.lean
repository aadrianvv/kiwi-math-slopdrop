import KiwiLean.R404.Dec23FirstFailureUpper
import KiwiLean.R404.Dec24ReferenceLengthUpper
import KiwiLean.R404.NolinPrintedStrips

/-! # The upper characteristic-length product from bulk pivotal control

The first failed coloured square of width n supplies a relaxed square
of width n+2. Only an upper bound on the hitting time is needed, so
the small single-site board and the two possible outer marker
conventions require no separate scale restriction. -/

namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
open Set MeasureTheory Filter Clock KiwiLean.R398.Arm
open scoped Topology

theorem single_hex_lower_of_sharp {d : ℝ} (hd : 0 < d)
    (sharp : Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) d) :
    Nolin.CriticalSingleHexLower := by
  have H := sharp.dilate (b := 2) (by norm_num)
  have ap : 0 < d / (2:ℝ)^(5/4:ℝ) := by positivity
  refine ⟨_,half_pos ap,?_⟩
  filter_upwards [(H.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_gt_nhds (half_lt_self ap))] with n hn
  exact hn.le

theorem length_upper_from_landed {ε d : ℝ} (hd : 0 < d)
    (sharp : Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) d)
    (land : Nolin.LandedLowerComparison ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ p : Bias, (p:ℝ) ≠ 1/2 →
      (nolinLength ε p:ℝ) ≤ K * referenceRadius p := by
  obtain ⟨C,hC,H⟩ := Nolin.upper_guard_from_landed (single_hex_lower_of_sharp hd sharp) land
  obtain ⟨K,hK,limit⟩ := Nolin.first_square_before_reference hC H
  refine ⟨K+1,by positivity,?_⟩
  intro p off
  obtain ⟨n,failure,bound⟩ := limit p (fun e => off (congrArg Subtype.val e))
  have pad : nolinLength ε p ≤ n+2 := by
    unfold nolinLength
    apply Nat.sInf_le
    refine ⟨by omega,?_⟩
    rw [relaxed_square_padded, minority_eq_nolin]
    exact failure.2
  have rp := referenceRadius_ge_one p off
  have h : (nolinLength ε p:ℝ) ≤ n+2 := by exact_mod_cast pad
  linarith only [h,bound,rp]

theorem upper_product_from_landed {ε d : ℝ} (hd : 0 < d)
    (sharp : Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) d)
    (land : Nolin.LandedLowerComparison ε) :
    ∃ G : ℝ, 0 < G ∧ ∀ (ρ : ℝ) (free : Bool), PublishedUpperProduct ε ρ G free := by
  obtain ⟨K,hK,H⟩ := length_upper_from_landed hd sharp land
  obtain ⟨C,hC,ax⟩ := axial_upper sharp
  refine ⟨K^(3/4:ℝ) * C,by positivity,?_⟩
  intro ρ free p off _
  let n := nolinLength ε p
  let δ := |(p:ℝ)-1/2|
  have dp : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr off)
  have R : referenceRadius p ^ (3/4:ℝ) = δ⁻¹ := by
    change (δ^(-(4/3:ℝ)))^(3/4:ℝ) = δ⁻¹
    rw [← Real.rpow_mul dp.le,show (-(4/3):ℝ)*(3/4) = -1 by norm_num,Real.rpow_neg_one]
  have pay : δ * (n:ℝ)^(3/4:ℝ) ≤ K^(3/4:ℝ) := by
    have grow := Real.rpow_le_rpow (Nat.cast_nonneg n) (H p off) (by norm_num : (0:ℝ) ≤ 3/4)
    rw [Real.mul_rpow hK.le (by unfold referenceRadius; positivity), R, ← div_eq_mul_inv] at grow
    rw [mul_comm]
    exact (le_div_iff₀ dp).mp grow
  have bound : (siteLaw critical).real (fourOriginWord free n) * (n:ℝ)^(5/4:ℝ) ≤ C :=
    (mul_le_mul_of_nonneg_right (measureReal_mono (four_word_to_envelope free n))
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans (ax n)
  have combine : (n:ℝ)^(3/4:ℝ) * (n:ℝ)^(5/4:ℝ) = (n:ℝ)^2 := by
    rcases n.eq_zero_or_pos with e|h
    · simp [e,Real.zero_rpow]
    · rw [← Real.rpow_add (Nat.cast_pos.mpr h)]
      norm_num
  change δ * (n:ℝ)^2 * (siteLaw critical).real (fourOriginWord free n) ≤ _
  rw [← combine]
  refine le_trans (le_of_eq ?_) (mul_le_mul pay bound
    (mul_nonneg measureReal_nonneg (by positivity)) (by positivity))
  ring

#print axioms length_upper_from_landed
#print axioms upper_product_from_landed
end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
