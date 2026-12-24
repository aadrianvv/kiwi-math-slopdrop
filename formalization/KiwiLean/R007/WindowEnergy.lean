import KiwiLean.R007.CoordinateSpread

/-! # Energy bounds for a multiplicative window of coordinates -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset Filter Real SideCLT
open scoped Classical

def cutW (k i : ℕ) := min 1 ((k:ℝ)/(i+1))
def windowW (D k R i : ℕ) := if D ≤ i ∧ i < R then cutW k i else 0
def steps {n : ℕ} (u : atArea n) (w : ℕ → ℝ) (i : Fin n.sqrt) : ℝ :=
  w i.val * weightedStep u i

private theorem tail_sq (k D R d : ℕ) (hr : 0 < R) :
    (∑ i : Fin d, (cutW k i.val - windowW D k R i.val)^2) ≤
      (min D d : ℕ) + ((k:ℝ)^2/R - k^2/(max R d:ℕ)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last]
    apply (add_le_add_left ih _).trans
    unfold windowW
    by_cases h : d < R
    · rw [max_eq_left h.le,max_eq_left h]
      by_cases h' : D ≤ d
      · rw [ite_eq_left ⟨h',h⟩,min_eq_left h',min_eq_left (by omega)]
        simp
      · rw [ite_eq_right (by omega),min_eq_right (by omega),min_eq_right (by omega)]
        have he : (cutW k d)^2 ≤ (1:ℝ)^2 :=
          pow_le_pow_left₀ (by positivity) (min_le_left ..) _
        push_cast
        linarith
    · have h' : R ≤ d := by omega
      rw [ite_eq_right (by omega),max_eq_right h',max_eq_right (by omega)]
      have he : (cutW k d)^2 ≤ ((k:ℝ)/(d+1))^2 :=
        pow_le_pow_left₀ (by positivity) (min_le_right ..) _
      have hd : 0 < (d:ℝ) := by exact_mod_cast hr.trans_le h'
      have ht : ((k:ℝ)/(d+1))^2 ≤ (k:ℝ)^2/d - (k:ℝ)^2/(d+1) := by
        field_simp
        nlinarith [sq_nonneg (k:ℝ)]
      have hm : ((min D d : ℕ):ℝ) ≤ ((min D (d+1):ℕ):ℝ) :=
        Nat.cast_le.mpr (min_le_min le_rfl (Nat.le_succ d))
      push_cast at *
      linarith

theorem outside_sq (k D R d : ℕ) (hr : 0 < R) (hk : k^2 ≤ (D+1)*R) :
    (∑ i : Fin d, (cutW k i.val - windowW D k R i.val)^2) ≤ 2*((D:ℝ)+1) := by
  apply (tail_sq k D R d hr).trans
  have he : (k:ℝ)^2/R ≤ D+1 :=
    (div_le_iff₀ (by positivity)).mpr (by exact_mod_cast hk)
  have hm : ((min D d:ℕ):ℝ) ≤ D := Nat.cast_le.mpr (min_le_left ..)
  linarith [show 0 ≤ (k:ℝ)^2/(max R d:ℕ) by positivity]

theorem steps_sq {n : ℕ} {C : ℝ} (hc : 0 < C) (h : PriceAt n C) (w : ℕ → ℝ) :
    (∑ u : atArea n, ∑ i, steps u w i ^ 2) ≤
      (∑ i : Fin n.sqrt, w i.val^2) * (2 * (layerSum * (C * partCount n * temperature n ^ 2))) := by
  rw [sum_comm,sum_mul]
  apply sum_le_sum
  intro i _
  simp only [steps,mul_pow,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  let f (u : atArea n) := weightX i.val u.val
  have hf (u) : 0 ≤ f u := by unfold f weightX; positivity
  have he (u : atArea n) : (weightedStep u i:ℝ) = f (flipAt n u) - f u := by
    simp [weightedStep,weightX,f,flipAt,mul_sub]
    exact Or.inl rfl
  refine le_trans (b := ∑ u : atArea n, (f (flipAt n u)^2 + f u^2)) ?_ ?_
  · apply sum_le_sum
    intro u _
    rw [he]
    nlinarith only [mul_nonneg (hf (flipAt n u)) (hf u)]
  rw [sum_add_distrib,Equiv.sum_comp (flipAt n) (fun u => f u ^ 2),← two_mul]
  exact mul_le_mul_of_nonneg_left (weightX_sum hc h i.val) (by norm_num)

def underpowered {n : ℕ} (w : ℕ → ℝ) (L : ℝ) (u : atArea n) :=
  (∑ i, steps u w i ^ 2) < 2*L^2

theorem weak_count {C L : ℝ} {n J D K R : ℕ} (hc : 0 < C) (h : PriceAt n C)
    (hj : 0 < J) (hk : 0 < K) (hr : D+K ≤ R) (hd : D+K ≤ n.sqrt)
    (ht : ((2*(D+K)+1+(D+K+1)*J:ℕ):ℝ) ≤ temperature n)
    (hl : 4*(J:ℝ)^2*L^2 = K * temperature n^2) :
    (J:ℝ) * (∑ u : atArea n, yes (underpowered (windowW D (D+K) R) L u)) ≤
      3 * (C * exp 2 * partCount n) := by
  let k := D+K
  let w := windowW D k R
  let M := temperature n
  let f (j : Fin K) : Fin n.sqrt := ⟨D+j.val,by omega⟩
  have hf : Function.Injective f := by
    intro a b hab
    have H : D+a.val = D+b.val := congrArg Fin.val hab
    exact Fin.ext (by omega)
  have hw (j : Fin K) : w (f j).val = 1 := by
    have h' : D+j.val+1 ≤ k := by unfold k; omega
    unfold w windowW cutW
    rw [ite_eq_left (by dsimp [f]; omega),min_eq_left]
    exact (one_le_div (by positivity)).mpr (by dsimp [f]; exact_mod_cast h')
  have hp := temperature_pos n
  have h1 (u : atArea n) : (K:ℝ)*yes (underpowered w L u) ≤
      K*yes (u.val.d < k) + 2 * ∑ j : Fin K, yes (smallStep J (f j) u) := by
    have h0 := sum_nonneg (s:=univ) (fun j _ => yes_nonneg (smallStep J (f j) u))
    by_cases hu : underpowered w L u
    · rw [yes_true hu]
      by_cases hs : u.val.d < k
      · rw [yes_true hs]
        linarith
      rw [yes_false hs]
      have he (j : Fin K) : M^2 ≤ M^2 * yes (smallStep J (f j) u) +
          (J:ℝ)^2 * steps u w (f j) ^ 2 := by
        by_cases hj' : smallStep J (f j) u
        · rw [yes_true hj',mul_one]
          exact le_add_of_nonneg_right (by positivity)
        rw [yes_false hj',mul_zero,zero_add,steps,hw,one_mul]
        have hl' : M ≤ J*|(weightedStep u (f j):ℝ)| := le_of_not_gt fun h' =>
          hj' ⟨by dsimp [f]; unfold k at hs; omega,h'⟩
        simpa [mul_pow] using pow_le_pow_left₀ hp.le hl' 2
      have hb := sum_le_sum (s:=univ) fun j _ => he j
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at hb
      have ha : (∑ j, steps u w (f j)^2) ≤ ∑ i, steps u w i^2 := by
        rw [← sum_image (f:=fun i => steps u w i ^ 2) hf.injOn]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      unfold underpowered at hu
      have hh := mul_le_mul_of_nonneg_left (ha.trans hu.le) (sq_nonneg (J:ℝ))
      apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
      unfold M at *
      linarith
    rw [yes_false hu,mul_zero]
    exact add_nonneg (mul_nonneg (by positivity) (yes_nonneg _)) (by positivity)
  have hs := sum_le_sum (s:=univ) (fun u _ => h1 u)
  rw [sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_comm (f := fun u j => yes (smallStep J (f j) u))] at hs
  have hh := short_side_count (k:=k) (J:=J) hc h (ht.trans (by linarith))
  have ha (j : Fin K) := small_step_count hc h hj (f j) (by
    apply le_trans _ ht
    dsimp [f]
    exact_mod_cast (show J*(D+j.val+1) ≤ 2*(D+K)+1+(D+K+1)*J by
      rw [mul_comm]; have := Nat.mul_le_mul_right J (show D+j.val+1 ≤ D+K+1 by omega); omega))
  have hb := sum_le_sum (s:=univ) (fun j _ => ha j)
  rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < K by positivity)
  change (K:ℝ)*((J:ℝ)*∑ u : atArea n, yes (underpowered w L u)) ≤ _
  linear_combination (J:ℝ) * hs + (K:ℝ) * hh + 2 * hb

#print axioms weak_count
#print axioms steps_sq
end KiwiLean.R007.Switch
