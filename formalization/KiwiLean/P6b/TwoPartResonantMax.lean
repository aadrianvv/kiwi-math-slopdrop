import KiwiLean.P6b.TwoPartResidue
import KiwiLean.P6b.TwoPartGap

/-! The exact maxima on the resonant subsequence. There is no
asymptotic competitor with a growing burden to discard. -/
namespace KiwiLean.P6b.TwoPart.Resonance
open Deletion Extremes Finset Filter
open scoped Topology
noncomputable section

def base (k : ℕ) := exponential P 2 (offset P (n k) (j k))
def share (recip : Bool) : ℝ := if recip then 5/6 else 9/10

theorem share_pos (recip : Bool) : 4/5 < share recip := by
  cases recip <;> norm_num [share]

theorem share_eq (recip : Bool) (k : ℕ) :
    reward recip P (n k) 2 (j k) = share recip := by
  rw [reward,residue_burden,masses.2]
  cases recip <;> norm_num [multiplier,minusCost,plusFactor,U,share,series,sum_range_succ]

theorem exp_mono {q r : ℕ} (d : ℝ) (h : q ≤ r) :
    exponential P q d ≤ exponential P r d := by
  have ha := (window_positive lower upper).2.1
  unfold exponential
  exact Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr h) ha.le))

theorem exp_credit : Real.exp (credit P) = 5/4 := by
  rw [credit,masses.1,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 4/5)]
  norm_num

theorem exp_slope : Real.exp (-slope P) = 1/4 := by
  rw [slope,masses.1,masses.2,Real.exp_neg,
    Real.exp_log (by norm_num : (0:ℝ) < (4/5)/(1/5))]
  norm_num

theorem shift_factor (k r : ℕ) :
    exponential P (2+3*r) (offset P (n k) (j k+r)) = base k * (125/256)^r := by
  let d := offset P (n k) (j k)
  have he : offset P (n k) (j k+r) = d+r := by unfold d offset; rw [Nat.cast_add]; ring
  have hh : Real.exp (-slope P+3*credit P) = 125/256 := by
    rw [Real.exp_add,exp_slope,
      show 3*credit P = ((3:ℕ):ℝ)*credit P by norm_num,
      Real.exp_nat_mul,exp_credit]
    norm_num
  rw [he,← hh,← Real.exp_nat_mul]
  change Real.exp (-slope P*(d+r)+credit P*((2+3*r:ℕ):ℝ)) =
    Real.exp (-slope P*d+credit P*((2:ℕ):ℝ)) * _
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

theorem other_factor {k q u : ℕ}
    (h : (q,u) ∈ candidates P (displacementCap P) (isolateCap P) (n k))
    (hne : (q,u) ≠ (2,j k)) :
    exponential P q (offset P (n k) u) ≤ base k * (4/5) := by
  obtain ⟨r,rfl,hq⟩ := cutoff h
  have hb : 0 < base k := Real.exp_pos _
  rcases Nat.eq_zero_or_pos r with hr|hr
  · subst r
    rw [Nat.add_zero] at hne ⊢
    have hq' : q ≤ 1 := by
      have hh : q ≠ 2 := fun hh ↦ hne (by rw [hh])
      omega
    refine (exp_mono _ hq').trans_eq ?_
    let d := offset P (n k) (j k)
    have h₁ : Real.exp (-credit P) = 4/5 := by rw [Real.exp_neg,exp_credit]; norm_num
    change Real.exp (-slope P*d+credit P*((1:ℕ):ℝ)) =
      Real.exp (-slope P*d+credit P*((2:ℕ):ℝ)) * (4/5)
    rw [← h₁,← Real.exp_add]
    congr 1
    push_cast
    ring
  · refine (exp_mono _ hq).trans ?_
    rw [shift_factor]
    refine mul_le_mul_of_nonneg_left ?_ hb.le
    exact (pow_le_of_le_one (by norm_num : (0:ℝ) ≤ 125/256) (by norm_num)
      hr.ne').trans (by norm_num)

theorem best_eq (recip : Bool) (k : ℕ) (hk : 0 < k) :
    best recip P (n k) = base k * share recip := by
  let T := candidates P (displacementCap P) (isolateCap P) (n k)
  let f (z : ℕ × ℕ) := exponential P z.1 (offset P (n k) z.2) * reward recip P (n k) z.1 z.2
  have he : best recip P (n k) = maximum T f := by
    unfold f T
    cases recip
    · rfl
    · simp [best,Mminus,minusScore,reward,multiplier,div_eq_mul_inv]
  have hc : (2,j k) ∈ T := candidate k hk
  have hf : f (2,j k) = base k*share recip := by
    change base k * reward recip P (n k) 2 (j k) = _
    rw [share_eq]
  rw [he,← hf]
  refine le_antisymm ?_ (le_maximum hc f)
  obtain ⟨⟨q,u⟩,hqu,hmax⟩ := maximum_attained (show T.Nonempty from ⟨_,hc⟩) f
  rw [hmax]
  by_cases h : (q,u) = (2,j k)
  · rw [h]
  rw [hf]
  have hh := other_factor hqu h
  have hb : 0 < base k := Real.exp_pos _
  exact (mul_le_of_le_one_right (Real.exp_pos _).le
    (reward_bounds lower upper recip (n k) q u).2).trans
    (hh.trans (mul_le_mul_of_nonneg_left (share_pos recip).le hb.le))

#print axioms shift_factor
#print axioms other_factor
#print axioms best_eq
end
end KiwiLean.P6b.TwoPart.Resonance
