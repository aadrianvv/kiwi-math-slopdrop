import KiwiLean.R007.MiddleCost

/-! # Joining favorable blocks preserves both comparisons and controls the net charges -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low.Middle
open MeasureTheory ProbabilityTheory Filter Real SideCLT BlockFourier Finset
open scoped ENNReal NNReal Classical Topology

variable {m w : ℕ} {M K R S : ℝ}

def net (M : ℝ) (u : ArrayPair m) := effect M 0 u.1 m + effect M 0 u.2 m

def lead (M K R : ℝ) (m : ℕ) : Set (ArrayPair m × ArrayPair m) :=
  {z | (∀ k, factor m k*(K*√(m:ℝ)) ≤ effect M 0 z.1.1 k - effect M 0 z.2.1 k ∧
              factor m k*(K*√(m:ℝ)) ≤ effect M 0 z.2.2 k - effect M 0 z.1.2 k) ∧
        |net M z.1| ≤ R ∧ |net M z.2| ≤ R}

theorem effect_join (M : ℝ) (x : Fin m → ℕ) (y : Fin w → ℕ) (k : ℕ) :
    effect M 0 (Fin.append x y) k = effect M 0 x k + effect M m y k := by
  unfold effect
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right,Fin.val_castAdd,Fin.val_natAdd,Nat.zero_add]

theorem effect_end (M : ℝ) (x : Fin m → ℕ) {k : ℕ} (h : m ≤ k) :
    effect M 0 x k = effect M 0 x m := by
  apply sum_congr rfl
  intro i _
  have he (r : ℕ) (hr : m ≤ r) : cutW r (0+i.val) = 1 := by
    rw [cutW,Nat.zero_add,min_eq_left]
    exact (one_le_div (by positivity)).mpr (by exact_mod_cast i.isLt.trans_le hr)
  rw [he k h,he m le_rfl]

theorem net_join (M : ℝ) (u : ArrayPair m) (v : ArrayPair w) :
    net M (extendPair u v) = net M u +
      (effect M m v.1 (m+w) + effect M m v.2 (m+w)) := by
  simp only [net,extendPair,effect_join]
  rw [effect_end _ _ (Nat.le_add_right _ _),effect_end M u.2 (Nat.le_add_right _ _)]
  ring

theorem effect_dev (hM : 0 < M) (hm : 0 < m) (x : Fin m → ℕ) :
    effect M 0 x m = √(m:ℝ)*dev hM x := by
  have he := effect_total M 0 x
  simp only [Nat.zero_add] at he
  rw [he,dev,centeredStatistic,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [target_id hM zero_lt_one,show rate hM zero_lt_one = boltzTilt M hM by simp [rate],
    div_one,div_one]
  field_simp

theorem effect_cap (_hM : 0 < M) (x y : Fin m → ℕ) (k : ℕ) :
    effect M 0 x k - effect M 0 y k =
      ((cappedMass k x:ℝ) - cappedMass k y) / M := by
  simp only [effect,Nat.zero_add,cappedMass,Nat.cast_sum,Nat.cast_mul]
  rw [←sum_sub_distrib,←sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro i _
  rw [←mul_sub,sub_sub_sub_cancel_right,←mul_sub,cellSize,div_mul_eq_mul_div,
    ←mul_div_assoc,←mul_assoc (cutW _ _),cutW,min_mul_of_nonneg _ _ (by positivity),one_mul,
    div_mul_cancel₀ _ (by positivity)]
  push_cast
  rw [min_comm]
  ring

theorem net_typical (hM : 0 < M) (hm : 0 < m) {u : ArrayPair m}
    (hu : u ∈ typical hM m R) : |net M u| ≤ 2*R*√(m:ℝ) := by
  rw [net,effect_dev hM hm,effect_dev hM hm,←mul_add,abs_mul,abs_of_nonneg (sqrt_nonneg _),
    mul_comm (2*R)]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  rw [two_mul]
  exact (abs_add_le ..).trans (add_le_add hu.1 hu.2)

theorem factor_twice (hm : 0 < m) (hk : 0 ≤ K) (k : ℕ) :
    factor (m+m) k * (K * √((↑(m+m:ℕ)):ℝ)) ≤ 2 * (factor m k * (K * √(m:ℝ))) := by
  have hf : factor (m+m) k ≤ factor m k := min_le_min le_rfl
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by push_cast; simp))
  have hs : √(((m+m:ℕ):ℝ)) ≤ 2*√(m:ℝ) := by
    apply sqrt_le_iff.mpr
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _),Nat.cast_add]
    exact ⟨by positivity,by linarith [Nat.cast_nonneg (α:=ℝ) m]⟩
  apply (mul_le_mul hf (mul_le_mul_of_nonneg_left hs hk) (by positivity)
    (factor_nonneg _ _)).trans_eq
  ring

def join (z v : ArrayPair m × ArrayPair m) :=
  (extendPair z.1 v.1,extendPair z.2 v.2.swap)

theorem join_lead (hm : 0 < m) (hk : 0 ≤ K) (hs : 0 ≤ S)
    {z v : ArrayPair m × ArrayPair m} (hz : z ∈ lead M S R m)
    (hv : v ∈ favorable M K m ×ˢ favorable M K m) :
    join z v ∈ lead M K (R + tolerance*√(m:ℝ)) (m+m) := by
  refine ⟨fun k => ?_,?_,?_⟩
  · simp only [join,extendPair,Prod.fst_swap,Prod.snd_swap,effect_join]
    have hh := factor_twice hm hk k
    have hu : 0 ≤ factor m k * (S*√(m:ℝ)) := mul_nonneg (factor_nonneg _ _) (by positivity)
    constructor <;> linarith only [hv.1.1 k,hv.2.1 k,hz.1 k,hh,hu]
  · change |net M (extendPair z.1 v.1)| ≤ _
    rw [net_join]
    exact (abs_add_le ..).trans (add_le_add hz.2.1 hv.1.2)
  change |net M (extendPair z.2 v.2.swap)| ≤ _
  rw [net_join,add_comm (effect M m _ _)]
  exact (abs_add_le ..).trans (add_le_add hz.2.2 hv.2.2)

#print axioms join_lead
end KiwiLean.R007.Switch.Low.Middle
