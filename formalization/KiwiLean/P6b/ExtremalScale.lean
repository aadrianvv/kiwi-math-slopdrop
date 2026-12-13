import KiwiLean.P6a.Attainment
import KiwiLean.P6b.FloorLower
import KiwiLean.P6b.MovingEnvelope

/-! P6b §4 before the phase analysis. The assumed unrestricted graph
upper bound is used only in the two directions with sharp constant one.
The opposite directions use actual layers and disjoint chains. -/
namespace KiwiLean.P6b.Extremes
open KiwiLean.P6a KiwiLean.P6b.Deletion KiwiLean.P6b.FloorParts Filter Topology
noncomputable section

def plusRatio (t : ℕ) (H : ℝ → ℝ) (p : ℝ) (n : ℕ) : ℝ :=
  ((fPlus n (1-p) : ℝ)/n.factorial) / movingB t H p n

def minusRatio (t : ℕ) (H : ℝ → ℝ) (p : ℝ) (n : ℕ) : ℝ :=
  (fMinus n p : ℝ) * movingB t H p n

variable {H : ℝ → ℝ} {t : ℕ} {p ε : ℝ}

/-- The two non-sharp directions, independent of the graph bound. -/
theorem construction_sides (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      c ≤ plusRatio t H p n ∧ minusRatio t H p n ≤ c⁻¹ := by
  let u := fun n ↦ largeMass t (cap p n)
  let v := fun n ↦ smallMass t (cap p n)
  have hc := cap_tendsto p
  have ha : Continuous (largeMass t) := by unfold largeMass massGap; fun_prop
  have hb : Continuous (smallMass t) := by unfold smallMass largeMass massGap; fun_prop
  have ha' : Tendsto u atTop (𝓝 (largeMass t p)) := (ha.tendsto p).comp hc
  have hb' : Tendsto v atTop (𝓝 (smallMass t p)) := (hb.tendsto p).comp hc
  obtain ⟨hb₀,hba,_,_,_⟩ := mass_equations ht hl hu
  have hbr := (hc.eventually_const_lt hl).and (hc.eventually_lt_const hu)
  have hpr : ∀ᶠ n in atTop, (t : ℝ)*u n+v n = 1 ∧
      (t : ℝ)*(u n)^2+(v n)^2 = p+(1-p)/n :=
    hbr.mono (fun _ q ↦ (mass_equations ht q.1 q.2).2.2.2)
  have hfloor := eventual_moving t p u v ha' hb' hb₀ hba hpr
  have hP : Tendsto (fun n ↦ prefactor t (cap p n)) atTop (𝓝 (prefactor t p)) :=
    ((prefactor_continuous t).tendsto p).comp hc
  obtain ⟨c,hc₀,hw⟩ := weight_lower ha' hb' hb₀ hba
    (hpr.mono (fun _ q ↦ q.1)) hP (prefactor_pos ht hl hu)
  refine ⟨c,hc₀,?_⟩
  filter_upwards [hbr,hfloor,hw,movingB_pos H ht hl hu] with n q hf hlow hB
  have he : movingB t H p n = prefactor t (cap p n) * bulk t n (u n) (v n) := by
    unfold movingB normalizer bulk u v
    rw [profile_on_branch h ht q.1 q.2,neg_mul_neg,mul_assoc]
  rw [← he] at hlow
  obtain ⟨_,_,_,hp,hm⟩ := hf
  constructor
  · rw [plusRatio,le_div_iff₀ hB]
    exact hlow.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hp) (by positivity))
  · have h₁ : (fMinus n p : ℝ) * ((weight t n (u n) : ℝ)/n.factorial) ≤ 1 := by
      rw [← mul_div_assoc,div_le_one (by positivity)]
      exact_mod_cast hm
    have h₂ := (mul_le_mul_of_nonneg_left hlow
      (show (0 : ℝ) ≤ fMinus n p by positivity)).trans h₁
    rw [minusRatio,← one_div,le_div_iff₀ hc₀]
    linarith only [h₂]

/-- Sharp upper side for f⁺ and lower side for f⁻. The test posets from
P6a are used here only to witness nonemptiness of the extremal families. -/
theorem sharp_sides (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ))
    (hs : SharpAt t H p) (he : 0 < ε) :
    ∀ᶠ n in atTop, plusRatio t H p n ≤ 1+ε ∧ 1-ε ≤ minusRatio t H p n := by
  obtain ⟨hp,hp'⟩ := branch_range ht hl hu
  filter_upwards [eventually_gt_atTop (0 : ℕ),movingB_pos H ht hl hu,
    sharp_envelope h ht hl hu hs he,
    attain h (sub_pos.mpr hp') (sub_lt_self _ hp) zero_lt_one,
    attain h hp hp' zero_lt_one] with n hn hB henv ha hb
  obtain ⟨c,e,hR,hc,_⟩ := ha.1
  obtain ⟨d,f,hS,hd,_⟩ := hb.2
  obtain ⟨hp₁,hm₁⟩ := envelope_extrema hn henv ⟨c,e,hR,hc⟩ ⟨d,f,hS,hd⟩
  refine ⟨(div_le_iff₀ hB).mpr hp₁,?_⟩
  have hpos : 0 < 1+ε := by positivity
  calc
    1-ε ≤ 1/(1+ε) := by rw [le_div_iff₀ hpos]; nlinarith [sq_nonneg ε]
    _ ≤ minusRatio t H p n := by
      rw [minusRatio,div_le_iff₀ hpos]
      linarith only [hm₁]

/-- Both ratios lie in a fixed positive compact interval eventually.
The two constant-one bounds are genuine limsup / liminf statements. -/
theorem extremal_scales (h : Scalar.Profile H) (ht : 1 ≤ t)
    (hl : 1/((t : ℝ)+1) < p) (hu : p < 1/(t : ℝ)) (hs : SharpAt t H p) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop,
       plusRatio t H p n ∈ Set.Icc c C ∧ minusRatio t H p n ∈ Set.Icc c C) ∧
    limsup (plusRatio t H p) atTop ≤ 1 ∧ 1 ≤ liminf (minusRatio t H p) atTop := by
  obtain ⟨c,hc,h₁⟩ := construction_sides h ht hl hu
  have h₂ := sharp_sides h ht hl hu hs (show (0:ℝ) < 1/2 by norm_num)
  have h₃ : ∀ᶠ n in atTop, plusRatio t H p n ∈ Set.Icc (min c (1/2)) (max c⁻¹ 2) ∧
      minusRatio t H p n ∈ Set.Icc (min c (1/2)) (max c⁻¹ 2) := by
    filter_upwards [h₁,h₂] with n h₁n h₂n
    exact ⟨⟨(min_le_left _ _).trans h₁n.1,
      (h₂n.1.trans (by norm_num : (1:ℝ)+1/2 ≤ 2)).trans (le_max_right _ _)⟩,
      ⟨(min_le_right _ _).trans ((by norm_num : (1:ℝ)/2 ≤ 1-1/2).trans h₂n.2),
        h₁n.2.trans (le_max_left _ _)⟩⟩
  have hu₁ : IsBoundedUnder (· ≤ ·) atTop (plusRatio t H p) :=
    ⟨_,eventually_map.mpr (h₃.mono (fun _ q ↦ q.1.2))⟩
  have hl₁ : IsBoundedUnder (· ≥ ·) atTop (plusRatio t H p) :=
    ⟨_,eventually_map.mpr (h₃.mono (fun _ q ↦ q.1.1))⟩
  have hu₂ : IsBoundedUnder (· ≤ ·) atTop (minusRatio t H p) :=
    ⟨_,eventually_map.mpr (h₃.mono (fun _ q ↦ q.2.2))⟩
  have hl₂ : IsBoundedUnder (· ≥ ·) atTop (minusRatio t H p) :=
    ⟨_,eventually_map.mpr (h₃.mono (fun _ q ↦ q.2.1))⟩
  refine ⟨⟨min c (1/2),max c⁻¹ 2,by positivity,by positivity,h₃⟩,
    (limsup_le_iff hl₁.isCoboundedUnder_le hu₁).mpr ?_,
    (le_liminf_iff hu₂.isCoboundedUnder_ge hl₂).mpr ?_⟩
  · intro b hb
    have hε : 0 < (b-1)/2 := by linarith
    filter_upwards [sharp_sides h ht hl hu hs hε] with n hn
    linarith only [hn.1,hb]
  · intro a ha
    have hε : 0 < (1-a)/2 := by linarith
    filter_upwards [sharp_sides h ht hl hu hs hε] with n hn
    linarith only [hn.2,ha]

#print axioms construction_sides
#print axioms sharp_sides
#print axioms extremal_scales
end
end KiwiLean.P6b.Extremes
