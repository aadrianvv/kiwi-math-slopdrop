import KiwiLean.R007.BallotEnergy
import KiwiLean.R007.LowerTransfer

/-! # Extending the central survival event to both omitted ranges

Below K subtract k/K of the K-cut. Above H subtract the H-cut.
The remaining weights are decreasing multiples of the corresponding
ballot charge. Thus only one ballot estimate per end is required.
-/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real Finset BlockFourier
open scoped ENNReal NNReal Classical Topology

variable {d : ℕ}

def early (K : ℕ) (i : Fin d) : ℕ := if i.val < K then i.val+1 else 0
def late (H : ℕ) (i : Fin d) : ℕ := i.val+1-H

theorem early_support (K : ℕ) :
    (univ.filter fun i : Fin d => early K i ≠ 0).card ≤ K := by
  apply le_trans (card_le_card_of_injOn Fin.val
    (t:=range K) _ (Fin.val_injective.injOn)) (card_range K).le
  intro i hi
  simp [early] at hi
  exact mem_range.mpr hi

theorem early_weight {k K : ℕ} (h : k ≤ K) (hp : 0 < K) (i : Fin d) :
    max (cutW k i.val - k/(K:ℝ)) 0 * early K i =
      (min k (i.val+1):ℕ) - k/(K:ℝ) * (min K (i.val+1):ℕ) := by
  rw [cutW,early]
  have hK : 0 < (K:ℝ) := by positivity
  by_cases hn : i.val < K
  · rw [ite_eq_left hn,min_eq_right (show i.val+1 ≤ K from hn)]
    have hl : (k:ℝ)/K ≤ min 1 ((k:ℝ)/(i.val+1)) :=
      le_min ((div_le_one hK).mpr (by exact_mod_cast h))
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hn))
    rw [max_eq_left (sub_nonneg.mpr hl),sub_mul,Nat.cast_succ,
      min_mul_of_nonneg _ _ (by positivity),one_mul,div_mul_cancel₀ _ (by positivity)]
    push_cast
    rw [min_comm]
  · have hh : K ≤ i.val+1 := by omega
    have hu : min 1 ((k:ℝ)/(i.val+1)) ≤ (k:ℝ)/K :=
      (min_le_right _ _).trans (div_le_div_of_nonneg_left (by positivity) hK
        (by exact_mod_cast hh))
    rw [ite_eq_right hn,max_eq_right (sub_nonpos.mpr hu),zero_mul,
      min_eq_left hh,min_eq_left (h.trans hh),div_mul_cancel₀ _ hK.ne',sub_self]

theorem late_weight {H k : ℕ} (h : H ≤ k) (i : Fin d) :
    min 1 (((k-H:ℕ):ℝ)/max 1 (late H i:ℝ)) * late H i =
      ((min k (i.val+1):ℕ):ℝ) - (min H (i.val+1):ℕ) := by
  have he : min k (i.val+1) = min (k-H) (late H i) + min H (i.val+1) := by
    unfold late
    omega
  rw [he,Nat.cast_add,add_sub_cancel_right]
  by_cases hp : late H i = 0
  · simp [hp]
  have hi : (1:ℝ) ≤ late H i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  rw [max_eq_right hi,min_mul_of_nonneg _ _ (by positivity),one_mul,
    div_mul_cancel₀ _ (by positivity),min_comm,Nat.cast_min]

def raw (v : ArrayPair d) (k : ℕ) := (cappedMass k v.2:ℝ) - cappedMass k v.1

theorem residual_sum (v : ArrayPair d) (k K : ℕ) (c : ℝ) (a : Fin d → ℕ)
    (w : Fin d → ℝ)
    (hw : ∀ i, w i * a i = (min k (i.val+1):ℕ) - c * (min K (i.val+1):ℕ)) :
    raw v k - c*raw v K = ∑ i, w i * (balStep a v i:ℝ) := by
  unfold raw cappedMass
  push_cast
  rw [←sum_sub_distrib,←sum_sub_distrib,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [balStep,Int.cast_mul,Int.cast_natCast,←mul_assoc,hw]
  push_cast
  ring

theorem early_bound {v : ArrayPair d} {k K : ℕ} {x : ℝ} (h : k ≤ K) (hp : 0 < K)
    (hv : v ∈ ballot (early K) x) :
    (k:ℝ)/K * raw v K - x ≤ raw v k := by
  let w (i : Fin d) := max (cutW k i.val - k/(K:ℝ)) 0
  have hm : Antitone w := by
    intro i j hij
    unfold w cutW
    gcongr
    exact hij
  have hw (i : Fin d) : w i ≤ 1 := by
    unfold w cutW
    exact max_le ((sub_le_self _ (by positivity)).trans (min_le_left _ _)) zero_le_one
  have hh := hv w (fun _ => le_max_right _ _) hm hw
  rw [←residual_sum v k K _ _ w (early_weight h hp)] at hh
  linarith

theorem late_bound {v : ArrayPair d} {H k : ℕ} {x : ℝ} (h : H ≤ k)
    (hv : v ∈ ballot (late H) x) :
    raw v H - x ≤ raw v k := by
  let w (i : Fin d) := min 1 (((k-H:ℕ):ℝ)/max 1 (late H i:ℝ))
  have hm : Antitone w := by
    intro i j hij
    unfold w late
    gcongr
    exact hij
  have hh := hv w (fun i => by unfold w; positivity) hm (fun i => min_le_left _ _)
  rw [←residual_sum v k H 1 _ w (by simpa only [one_mul] using
    (late_weight (d:=d) h)),one_mul] at hh
  linarith

#print axioms early_bound
#print axioms late_bound
end KiwiLean.R007.Switch.Low
