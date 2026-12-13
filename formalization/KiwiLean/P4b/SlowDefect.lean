import KiwiLean.P4b.UniformShapes
import KiwiLean.P4b.StrictCovariance
import KiwiLean.P4b.SlowKernel

/-! A single slow covariance repairs all on-band time dilations, with a
uniform quadratic-exponential margin. -/
namespace KiwiLean.P4b
open Real Set
noncomputable section

def Repairs (l κ c : ℝ) : Prop :=
  ∀ h ∈ band l, ∀ u ∈ Icc (1:ℝ) 2, ∀ t : ℝ, 0 ≤ t →
    c * lagWeight κ t ≤ slow κ t - R h (u*t)

variable {l m h t u κ c : ℝ}

private theorem min_strict {A : Set (ℝ × ℝ)} (f : ℝ × ℝ → ℝ)
    (hc : IsCompact A) (hf : ContinuousOn f A) (hp : ∀ z ∈ A, 0 < f z) :
    ∃ b : ℝ, 0 < b ∧ ∀ z ∈ A, b ≤ f z := by
  by_cases hn : A.Nonempty
  · obtain ⟨z,hz,hmin⟩ := hc.exists_isMinOn hn hf
    exact ⟨f z, hp z hz, fun x hx ↦ hmin hx⟩
  exact ⟨1, zero_lt_one, fun x hx ↦ (hn ⟨x,hx⟩).elim⟩

theorem gap_minimum (hl : 0 < l) (T : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ h ∈ band l, ∀ t ∈ Icc (0:ℝ) T, b ≤ gapQuot h t := by
  let A := band l ×ˢ Icc (0:ℝ) T
  have hc : IsCompact A := isCompact_Icc.prod isCompact_Icc
  obtain ⟨b,hb,hmin⟩ := min_strict (fun z ↦ gapQuot z.1 z.2) hc
    (fun z hz ↦ (gap_continuous (p := z) (band_pos hl hz.1)).continuousWithinAt)
    (fun z hz ↦ gap_pos (band_pos hl hz.1) (band_upper hl hz.1) hz.2.1)
  exact ⟨b,hb,fun h hh t ht ↦ hmin (h,t) ⟨hh,ht⟩⟩

private theorem slow_tail (hl : 0 < l) (hh : h ∈ band l) (hu : 1 ≤ u)
    (hκ : κ ≤ l/2) (ht : 0 < t) (hT : 2*log 20 / l ≤ t) :
    R h (u*t) ≤ exp (-κ*t)/2 := by
  have ht' : t ≤ u*t := le_mul_of_one_le_left ht.le hu
  have hu' := ht.trans_le ht'
  have he := (R_estimate (band_pos hl hh) (band_upper hl hh) hh.1
    (by linarith [hh.2]) hu').2
  have hp : mode (-l) (u*t) ≤ exp (-log 20 + -κ*t) := by
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ hl] at hT
    linarith only [mul_le_mul_of_nonneg_right hκ ht.le,
      mul_le_mul_of_nonneg_left ht' hl.le, hT]
  rw [exp_add, exp_neg, exp_log (by norm_num : (0:ℝ) < 20)] at hp
  linarith only [he,hp]

private theorem compact_defect {L b : ℝ} (hl : 0 < l) (hκ : 0 < κ)
    (hb : 0 < b) (hb' : 2*κ^2 ≤ b/2)
    (hg : ∀ h ∈ band l, ∀ t ∈ Icc (0:ℝ) (2*L), b ≤ gapQuot h t)
    (hh : h ∈ band l) (hu : u ∈ Icc (1:ℝ) 2) (ht : 0 ≤ t) (ht' : t ≤ L) :
    b/2*t^2 ≤ slow κ t - R h (u*t) := by
  have h₀ : t ≤ u*t := le_mul_of_one_le_left ht hu.1
  have h₁ : u*t ≤ 2*L := (mul_le_mul_of_nonneg_right hu.2 ht).trans
    (mul_le_mul_of_nonneg_left ht' (by norm_num))
  have hs : b*t^2 ≤ 1 - R h (u*t) := by
    rw [gap_identity (band_pos hl hh) (ht.trans h₀), mul_comm b]
    exact mul_le_mul (pow_le_pow_left₀ ht h₀ _) (hg h hh _ ⟨ht.trans h₀,h₁⟩)
      hb.le (sq_nonneg _)
  linarith only [hs, (slow_bounds hκ.le ht).2.2, mul_le_mul_of_nonneg_right hb' (sq_nonneg t)]

/-- Equation (6), uniformly on h ∈ [l,1-l], u ∈ [1,2]. -/
theorem slow_defect (hl : 0 < l) :
    ∃ κ c : ℝ, 0 < κ ∧ κ < l/4 ∧ 0 < c ∧ Repairs l κ c := by
  let L := 2*log 20/l
  obtain ⟨b,hb,hg⟩ := gap_minimum hl (2*L)
  let κ := min (l/8) (min 1 (b/4))
  have hκ : 0 < κ := by unfold κ; positivity
  have he : κ < l/4 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hk : κ ≤ min 1 (b/4) := min_le_right _ _
  have hb' : 2*κ^2 ≤ b/2 := by
    nlinarith [hk.trans (min_le_left _ _), hk.trans (min_le_right _ _)]
  refine ⟨κ, min (1/2) (b/2), hκ, he, by positivity, ?_⟩
  intro h hh u hu t ht
  have hv := (slow_bounds hκ.le ht).1
  have hw : lagWeight κ t ≤ exp (-κ*t) := mul_le_of_le_one_left
    (exp_pos _).le (min_le_right _ _)
  rcases le_or_gt t L with ht' | ht'
  · have hs : lagWeight κ t ≤ t^2 := by
      unfold lagWeight
      exact (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) ht))).trans
          (min_le_left _ _)
    exact (mul_le_mul (min_le_right _ _) hs (weight_nonneg _ _) (by positivity)).trans
      (compact_defect hl hκ hb hb' hg hh hu ht ht')
  have hp : 0 < L := by unfold L; exact div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) hl
  have hq := slow_tail hl hh hu.1 (show κ ≤ l/2 by linarith) (hp.trans ht') ht'.le
  exact (mul_le_mul (min_le_left _ _) hw (weight_nonneg _ _) (by norm_num)).trans
    (by linarith only [hv,hq])

#print axioms slow_defect
end
end KiwiLean.P4b
