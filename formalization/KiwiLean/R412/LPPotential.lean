import KiwiLean.R412.LPNormalize
import KiwiLean.R412.LPQuantize
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.Pow

/-!
# R412: the polynomial rescaling limit

The product of the squared row norms decreases by a factor at most
255/256 per unsuccessful pass. A positive margin witnessed inside
radius two gives a lower bound for each factor. This suffices without
volumes of ellipsoids or an a priori lower bound on singular values.
-/

set_option autoImplicit false
open Finset
namespace KiwiLean.R412.Adaptive.Rescale

variable {ι : Type*} [Fintype ι] {m L K : ℕ} {a : ι → Point m} {u : Point m}

def potential (a : ι → Point m) := ∏ i, size (a i)

def rounds (n L : ℕ) := 256 * ((2*L+2)*n+1)

lemma rounds_pos (n L : ℕ) : 0 < rounds n L := by
  unfold rounds; positivity

lemma initial_potential (ha : ∀ i, size (a i) ≤ 1) : potential a ≤ 1 :=
  prod_le_one₀ (fun _ _ => size_nn _) (fun i _ => ha i)

lemma potential_step [DecidableEq ι] {w : Point m}
    (hw : size w ≤ 9) (j : ι) (hj : size (shrink w (a j)) ≤ 255/256 * size (a j)) :
    potential (fun i => shrink w (a i)) ≤ 255/256 * potential a := by
  unfold potential
  rw [← mul_prod_erase _ _ (mem_univ j),← mul_prod_erase univ (fun i => size (a i)) (mem_univ j),
    ← mul_assoc]
  exact mul_le_mul hj (prod_le_prod₀ (fun _ _ => size_nn _) (fun _ _ => shrink_le hw _))
    (prod_nonneg fun _ _ => size_nn _) (mul_nonneg (by norm_num) (size_nn _))

lemma shrink_mult (x w : Point m) (r : ℚ) : shrink w (mult r x) = mult r (shrink w x) := by
  rw [shrink,dot_mult,shrink]
  funext i
  simp only [Pi.sub_apply,mult]
  ring

lemma normalized_drop {x u : Point m} (hK : 0 < K) (hx : size x ≤ 1)
    (hu : size u ≤ 4) (hm : margin L ≤ dot x u) :
    size (shrink (rounded K (normalized L x)) x) ≤ 255/256 * size x := by
  have hh := round_drop hK (normal_upper hx L) (normal_lower hm hu)
  unfold normalized at hh
  rw [shrink_mult,size_mult,size_mult (factor x (L+1)) x,mul_left_comm] at hh
  have hp : (0:ℚ) < factor x (L+1) := Nat.cast_pos.mpr (factor_limits x _).1
  exact le_of_mul_le_mul_left hh (by positivity)

lemma potential_limit (n L : ℕ) :
    (255/256:ℚ)^rounds n L < (1/2^(2*L+2))^n := by
  have h : (255/256:ℚ)^256 ≤ 1/2 := by
    have hh := one_add_mul_le_pow (show (-2:ℚ) ≤ 1/255 by norm_num) 256
    have he : (2:ℚ) ≤ (256/255:ℚ)^256 := by
      rw [show (256/255:ℚ) = 1+1/255 by norm_num]
      exact le_trans (by norm_num) hh
    rw [show (255/256:ℚ) = (256/255:ℚ)⁻¹ by norm_num,inv_pow,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) he
  rw [rounds,pow_mul]
  refine (pow_le_pow_left₀ (by positivity) h _).trans_lt ?_
  rw [pow_succ,show (1:ℚ)/2^(2*L+2) = (1/2:ℚ)^(2*L+2) by rw [div_pow,one_pow],← pow_mul]
  exact mul_lt_of_lt_one_right (by positivity) (by norm_num)

lemma potential_obstruction (hm : ∀ i, margin L ≤ dot (a i) u) (hu : size u ≤ 4) :
    (255/256:ℚ)^rounds (Fintype.card ι) L < potential a := by
  refine (potential_limit _ _).trans_le ?_
  rw [← card_univ,← prod_const]
  refine prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => ?_)
  rw [div_le_iff₀ (by positivity),mul_comm,show 2*L+2 = (L+1)*2 by omega,pow_mul]
  exact margin_size (hm i) hu

#print axioms normalized_drop
#print axioms potential_obstruction
end KiwiLean.R412.Adaptive.Rescale
