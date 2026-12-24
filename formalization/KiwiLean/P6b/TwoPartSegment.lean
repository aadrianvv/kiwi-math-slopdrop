import Mathlib

/-! P6b, two-part corrections. A uniform finite error bound for the
one-segment multiplier; no interchange of an infinite sum and a limit. -/
namespace KiwiLean.P6b.TwoPart
open Finset Filter Topology
noncomputable section

/-- N = m+j; a placement after r initial small-chain elements has
choose(N-r,m) continuations. -/
def placements (m j h : ℕ) := ∑ r ∈ range (h+1), (m+j-r).choose m

def runProb (m j r : ℕ) : ℝ :=
  ((m+j-r).choose m : ℝ) / (m+j).choose m

def smallFrac (m j : ℕ) : ℝ := (j : ℝ) / ((m : ℝ)+j)

def series (b : ℝ) (h : ℕ) : ℝ := ∑ r ∈ range (h+1), b^r

def placementRatio (m j h : ℕ) : ℝ := (placements m j h : ℝ) / (m+j).choose m

theorem placements_hockey (m j h : ℕ) (hh : h ≤ j) :
    placements m j h + (m+j-h).choose (m+1) = (m+j+1).choose (m+1) := by
  induction h with
  | zero =>
    rw [placements,Nat.zero_add,sum_range_one,Nat.sub_zero]
    exact (Nat.choose_succ_succ' (m+j) m).symm
  | succ h ih =>
    have step : (m+j-(h+1)).choose m + (m+j-(h+1)).choose (m+1) =
        (m+j-h).choose (m+1) := by
      rw [← Nat.choose_succ_succ',show m+j-(h+1)+1 = m+j-h by omega]
    unfold placements at *
    rw [sum_range_succ,add_assoc,step]
    exact ih (by omega)

private theorem run_step {j r : ℕ} (m : ℕ) (hr : r < j) :
    (m+j-(r+1)).choose m * (m+j) ≤ (m+j-r).choose m * j := by
  have he := Nat.choose_mul_succ_eq (m+j-(r+1)) m
  rw [show m+j-(r+1)+1 = m+j-r by omega,show m+j-r-m = j-r by omega] at he
  have hi : (j-r)*(m+j) ≤ j*(m+j-r) := by
    rw [Nat.sub_mul,Nat.mul_sub]
    apply Nat.sub_le_sub_left
    rw [Nat.mul_comm r]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m+j-r by omega)
  rw [mul_right_comm _ (m+j) (m+j-r),he,mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left _ hi

theorem run_le_power {m j r : ℕ} (hm : 0 < m) (hr : r ≤ j) :
    runProb m j r ≤ smallFrac m j ^ r := by
  have hc : 0 < ((m+j).choose m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _))
  induction r with
  | zero => simp [runProb,hc.ne']
  | succ r ih =>
    rw [pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih (by omega))
      (show 0 ≤ smallFrac m j by unfold smallFrac; positivity))
    rw [runProb,runProb,smallFrac,div_mul_div_comm,div_le_div_iff₀ hc (by positivity)]
    have hi : ((m+j-(r+1)).choose m : ℝ) * ((m : ℝ)+j) ≤
        ((m+j-r).choose m : ℝ) * j := by exact_mod_cast run_step m hr
    rw [← mul_assoc,mul_right_comm _ ((m+j).choose m : ℝ)]
    exact mul_le_mul_of_nonneg_right hi hc.le

theorem placementRatio_eq_sum (m j h : ℕ) :
    placementRatio m j h = ∑ r ∈ range (h+1), runProb m j r := by
  simp only [placementRatio,placements,Nat.cast_sum,runProb,Finset.sum_div]

theorem placementRatio_full (m j : ℕ) :
    placementRatio m j j = ((m : ℝ)+j+1)/((m : ℝ)+1) := by
  have h := placements_hockey m j j le_rfl
  rw [show m+j-j=m by omega,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m),add_zero] at h
  have hc : 0 < ((m+j).choose m : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right _ _))
  rw [placementRatio,h,div_eq_div_iff hc.ne' (by positivity)]
  exact_mod_cast (Nat.add_one_mul_choose_eq (m+j) m).symm

theorem series_upper {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1) (h : ℕ) :
    series b h ≤ 1/(1-b) := by
  rw [series,le_div_iff₀ (sub_pos.mpr hb'),geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hb _)

theorem smallFrac_lt {m : ℕ} (hm : 0 < m) (j : ℕ) : smallFrac m j < 1 := by
  rw [smallFrac, div_lt_one (by positivity)]
  exact lt_add_of_pos_left _ (Nat.cast_pos.mpr hm)

/-- The finite discrepancy increases with h because every prefix
probability is dominated by the corresponding power. Extend to h=j
and telescope to get exactly the stated uniform upper bound. -/
theorem placement_gap {m j h : ℕ} (hm : 0 < m) (hh : h ≤ j) :
    0 ≤ series (smallFrac m j) h - placementRatio m j h ∧
    series (smallFrac m j) h - placementRatio m j h ≤
      (j : ℝ)/((m : ℝ)*(m+1)) := by
  let D (r : ℕ) := smallFrac m j ^ r - runProb m j r
  have hd (r : ℕ) (hr : r ∈ range (j+1)) : 0 ≤ D r :=
    sub_nonneg.mpr (run_le_power hm (Nat.lt_succ_iff.mp (mem_range.mp hr)))
  have he (k : ℕ) : series (smallFrac m j) k - placementRatio m j k =
      ∑ r ∈ range (k+1), D r := by
    rw [series,placementRatio_eq_sum,← sum_sub_distrib]
  have sub : range (h+1) ⊆ range (j+1) := range_mono (Nat.succ_le_succ hh)
  constructor
  · rw [he]
    exact sum_nonneg (fun r hr ↦ hd r (sub hr))
  · calc
      _ ≤ series (smallFrac m j) j - placementRatio m j j := by
        rw [he,he]
        exact sum_le_sum_of_subset_of_nonneg sub (fun r hr _ ↦ hd r hr)
      _ ≤ 1/(1-smallFrac m j) - ((m : ℝ)+j+1)/((m : ℝ)+1) := by
        rw [placementRatio_full]
        exact sub_le_sub (series_upper (by unfold smallFrac; positivity)
          (smallFrac_lt hm j) j) le_rfl
      _ = _ := by
        have h₀ : 1-smallFrac m j = (m : ℝ)/((m : ℝ)+j) := by
          unfold smallFrac
          field_simp
          ring
        rw [h₀]
        field_simp
        ring

private theorem series_step (b : ℝ) (h : ℕ) :
    series b (h+1) = b * series b h + 1 := geom_sum_succ

theorem series_lipschitz {x y : ℝ} (hx : 0 ≤ x) (hx' : x < 1)
    (hy : 0 ≤ y) (hy' : y < 1) (h : ℕ) :
    |series x h - series y h| ≤ |x-y|/((1-x)*(1-y)) := by
  have h₁ := sub_pos.mpr hx'
  have h₂ := sub_pos.mpr hy'
  induction h with
  | zero =>
    have hz (z : ℝ) : series z 0 = 1 := by simp [series]
    rw [hz,hz,sub_self,abs_zero]
    positivity
  | succ h ih =>
    rw [series_step,series_step]
    have hn : 0 ≤ series y h := sum_nonneg (fun _ _ ↦ pow_nonneg hy _)
    calc
      _ = |x*(series x h-series y h)+(x-y)*series y h| := by congr 1; ring
      _ ≤ |x*(series x h-series y h)| + |(x-y)*series y h| := abs_add_le _ _
      _ ≤ x*(|x-y|/((1-x)*(1-y)))+|x-y| * (1/(1-y)) := by
        rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg hn]
        exact add_le_add (mul_le_mul_of_nonneg_left ih hx)
          (mul_le_mul_of_nonneg_left (series_upper hy hy' h) (abs_nonneg _))
      _ = _ := by field_simp; ring

theorem placement_error {m j h : ℕ} (hm : 0 < m) (hh : h ≤ j)
    {b : ℝ} (hb : 0 ≤ b) (hb' : b < 1) :
    |placementRatio m j h - series b h| ≤
      (j : ℝ)/((m : ℝ)*(m+1)) + |smallFrac m j-b|/((1-smallFrac m j)*(1-b)) := by
  obtain ⟨hl,hu⟩ := placement_gap hm hh
  refine (abs_sub_le _ (series (smallFrac m j) h) _).trans (add_le_add ?_ ?_)
  · rw [abs_sub_comm,abs_of_nonneg hl]
    exact hu
  · exact series_lipschitz (by unfold smallFrac; positivity) (smallFrac_lt hm j) hb hb' h

/-- Uniform in the length h of the incomparability segment. The series
is the reciprocal of the manuscript's correction V when q > 0. -/
theorem placementRatio_moving {m j h : ℕ → ℕ} {b : ℝ}
    (hm : Tendsto (fun n ↦ (m n : ℝ)) atTop atTop)
    (hx : Tendsto (fun n ↦ smallFrac (m n) (j n)) atTop (𝓝 b))
    (hb : 0 ≤ b) (hb' : b < 1) (hh : ∀ᶠ n in atTop, h n ≤ j n) :
    Tendsto (fun n ↦ placementRatio (m n) (j n) (h n) - series b (h n)) atTop (𝓝 0) := by
  have h₀ : Tendsto (fun _ : ℕ ↦ b) atTop (𝓝 b) := tendsto_const_nhds
  have h₁ : Tendsto (fun _ : ℕ ↦ (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have hm' : Tendsto (fun n ↦ (m n : ℝ)+1) atTop atTop := by
    refine tendsto_atTop.2 fun z ↦ ?_
    filter_upwards [hm.eventually (eventually_ge_atTop z)] with n hn
    exact hn.trans (le_add_of_nonneg_right zero_le_one)
  have hc := sub_pos.mpr hb'
  have ht := (hx.div (h₁.sub hx) hc.ne').div_atTop hm'
  have hs := (hx.sub h₀).abs.div ((h₁.sub hx).mul (h₁.sub h₀)) (mul_pos hc hc).ne'
  rw [sub_self,abs_zero,zero_div] at hs
  have he := ht.add hs
  rw [zero_add] at he
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hh,hm.eventually (eventually_gt_atTop 0),
    he.eventually_lt_const hε] with n hhn hn hen
  have hmn : 0 < m n := by exact_mod_cast hn
  have hden : 1-smallFrac (m n) (j n) = (m n : ℝ)/((m n : ℝ)+j n) := by
    unfold smallFrac
    field_simp
    ring
  have heq : smallFrac (m n) (j n)/(1-smallFrac (m n) (j n))/((m n : ℝ)+1) =
      (j n : ℝ)/((m n : ℝ)*(m n+1)) := by
    rw [hden,smallFrac]
    field_simp
  rw [Real.dist_eq,sub_zero]
  refine (placement_error hmn hhn hb hb').trans_lt ?_
  rw [← heq]
  exact hen

#print axioms placements_hockey
#print axioms placementRatio_eq_sum
#print axioms placement_gap
#print axioms placement_error
#print axioms placementRatio_moving
end
end KiwiLean.P6b.TwoPart
