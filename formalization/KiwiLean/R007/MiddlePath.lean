import KiwiLean.R007.TwinRate

/-! # A common envelope for all cuts of a geometric block

A weighted sum is bounded by the terminal fluctuation plus an average
of the absolute prefix fluctuations. The variation of each cut weight
over one cell is at most its initial value divided by the offset.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Middle
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

variable {m w : ℕ}

def factor (m k : ℕ) := min 1 ((k:ℝ)/m)

theorem factor_nonneg (m k : ℕ) : 0 ≤ factor m k := by unfold factor; positivity

theorem upper_cut (hm : 0 < m) (k i : ℕ) :
    cutW k (m+i) ≤ factor m k := by
  apply min_le_min le_rfl
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) i])

theorem lower_cut (hm : 0 < m) (k : ℕ) (i : Fin m) :
    factor m k / 2 ≤ cutW k (m+i.val) := by
  have hp : (0:ℝ) < m := by positivity
  apply le_min
  · linarith [show factor m k ≤ 1 from min_le_left ..]
  apply le_trans (div_le_div_of_nonneg_right
    (show factor m k ≤ (k:ℝ)/m from min_le_right ..) (by norm_num : (0:ℝ) ≤ 2))
  rw [div_div]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  push_cast
  linarith [show (i.val:ℝ)+1 ≤ m by exact_mod_cast i.isLt]

theorem cut_drop (hm : 0 < m) (k i : ℕ) :
    |cutW k (m+i) - cutW k (m+(i+1))| ≤ factor m k / m := by
  let a := ((m+i:ℕ):ℝ)+1
  have ha : 0 < a := by unfold a; positivity
  have hb : (0:ℝ) < m := by positivity
  have hl : (m:ℝ) ≤ a := by unfold a; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) i]
  let u := cutW k (m+i)
  let v := cutW k (m+(i+1))
  have hv : v = min 1 ((k:ℝ)/(a+1)) := by unfold v; rw [cutW,←Nat.add_assoc,Nat.cast_succ]
  have hu : u = min 1 ((k:ℝ)/a) := rfl
  have ht : v ≤ u := by
    rw [hu,hv]
    exact min_le_min le_rfl (div_le_div_of_nonneg_left (by positivity) ha (by linarith))
  rw [abs_of_nonneg (sub_nonneg.mpr ht)]
  have he : u*a ≤ v*(a+1) := by
    rw [hu,hv,min_mul_of_nonneg _ _ ha.le,min_mul_of_nonneg _ _ (by positivity),
      one_mul,one_mul,div_mul_cancel₀ _ ha.ne',div_mul_cancel₀ _ (by positivity)]
    exact min_le_min (by linarith) le_rfl
  apply (le_div_iff₀ hb).mpr
  apply (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr ht)).trans
  change (u-v)*a ≤ _
  linarith only [he,ht,show u ≤ factor m k from upper_cut hm k i]

def cum (z : Fin w → ℝ) (t : Fin (w+1)) :=
  ∑ i : Fin t.val, z (i.castLE (Nat.le_of_lt_succ t.isLt))

def bill (m : ℕ) (z : Fin w → ℝ) :=
  |cum z (Fin.last w)| + (∑ i : Fin w, |cum z i.succ|) / m

theorem step (z : Fin w → ℝ) (i : Fin w) :
    cum z i.succ = cum z i.castSucc + z i := by
  unfold cum
  exact Fin.sum_univ_castSucc (fun j : Fin (i.val+1) => z (j.castLE i.isLt))

theorem telescope (f : Fin (w+1) → ℝ) :
    (∑ i : Fin w, (f i.succ - f i.castSucc)) = f (Fin.last w) - f 0 := by
  have he := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  rw [sum_sub_distrib]
  linarith

theorem sum_cut (hm : 0 < m) (z : Fin w → ℝ) (k : ℕ) :
    |∑ i, cutW k (m+i.val)*z i| ≤ factor m k * bill m z := by
  let f (i : Fin (w+1)) := cutW k (m+i.val)
  have he : (∑ i, f i.castSucc*z i) =
      f (Fin.last w) * cum z (Fin.last w) +
        ∑ i : Fin w, (f i.castSucc-f i.succ)*cum z i.succ := by
    have hh := telescope (fun i => f i*cum z i)
    rw [show cum z 0 = 0 by change (∑ i : Fin 0, z (i.castLE (Nat.zero_le w))) = 0; simp,mul_zero,sub_zero] at hh
    rw [←hh,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [step]
    ring
  change |∑ i, f i.castSucc*z i| ≤ _
  rw [he,bill,mul_add,←mul_div_assoc,mul_comm (factor m k) (∑ i : Fin w, |cum z i.succ|),
    mul_div_assoc,sum_mul]
  apply (abs_add_le ..).trans
  apply add_le_add
  · rw [abs_mul,abs_of_nonneg (show 0 ≤ f (Fin.last w) by unfold f cutW; positivity)]
    exact mul_le_mul_of_nonneg_right (upper_cut hm _ _) (abs_nonneg _)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (cut_drop hm k i.val) (abs_nonneg _)

#print axioms sum_cut
end KiwiLean.R007.Switch.Low.Middle
