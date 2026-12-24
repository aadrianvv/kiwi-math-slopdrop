import KiwiLean.R404.MixCharges

/-! # The uniform annular power bounds and the cost of a bounded gap -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Nolin Nolin.Gates Clock PivotalAngle
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical
open GPSLocal GPSMarks Real
variable {s r b t n m : ℕ} {S : Set Site} {E F : Set Config} {ε : ℝ}

def ratio (s t : ℕ) := (((s:ℝ)+1)/t)^(5/4:ℝ)

theorem ratio_pos (tp : 1 ≤ t) (s : ℕ) : 0 < ratio s t := by unfold ratio;positivity

theorem charge_lower {K c : ℝ} (k1 : 1 ≤ K) (upper : FrozenOrder K)
    (tp : 1 ≤ t) (low : c ≤ charge 0 t * (t:ℝ)^(5/4:ℝ)) (st : s < t) :
    c * ratio s t ≤ K * 2^(5/4:ℝ) * charge s t := by
  have kp := zero_lt_one.trans_le k1
  have p := ch_nn s t
  have tp' : 0 < (t:ℝ) := by positivity
  apply (mul_le_mul_of_nonneg_right low (ratio_pos tp s).le).trans
  unfold ratio
  rw [div_rpow (by positivity) tp'.le,mul_assoc,mul_div_cancel₀ _ (by positivity)]
  rcases Nat.eq_zero_or_pos s with h|sp
  · subst s
    have le : 1 ≤ (2:ℝ)^(5/4:ℝ) := one_le_rpow (by norm_num) (by norm_num)
    rw [Nat.cast_zero,zero_add,one_rpow,mul_one]
    exact le_mul_of_one_le_left p (one_le_mul_of_one_le_of_one_le k1 le)
  have short : charge 0 s * ((s:ℝ)+1)^(5/4:ℝ) ≤ K * (2:ℝ)^(5/4:ℝ) := by
    have past : charge 0 s ≤ K * ((0+1)/(s:ℝ))^(5/4:ℝ) := by
      simpa only [Nat.cast_zero,frozenCost,charge,mass] using upper 0 s sp
    apply (mul_le_mul_of_nonneg_right past (by positivity :
      0 ≤ ((s:ℝ)+1)^(5/4:ℝ))).trans
    rw [mul_assoc,← mul_rpow (by positivity) (by positivity)]
    apply mul_le_mul_of_nonneg_left _ kp.le
    apply rpow_le_rpow (by positivity) _ (by norm_num)
    have ps : 1 ≤ (s:ℝ) := by exact_mod_cast sp
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (s:ℝ))]
    linarith
  apply (mul_le_mul_of_nonneg_right (split_charge (Nat.zero_le s) sp st.le)
    (by positivity : 0 ≤ ((s:ℝ)+1)^(5/4:ℝ))).trans
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right short p

structure Rates (K : ℝ) (N : ℕ) : Prop where
  k1 : 1 ≤ K
  np : 1 ≤ N
  upper : ∀ {s t : ℕ}, s < t → charge s t ≤ K * ratio s t
  lower : ∀ {s t : ℕ}, N ≤ t → s < t → ratio s t ≤ K * charge s t

theorem rates {d : ℝ} (dp : 0 < d)
    (order : PowerOrder (fun R => Clock.weight (diskExit R)) d) :
    ∃ K : ℝ, ∃ N : ℕ, Rates K N := by
  obtain ⟨K,k1,up⟩ := frozen_order dp order
  obtain ⟨c,cp,lo⟩ := root_lower dp order
  obtain ⟨N,hn⟩ := eventually_atTop.mp lo
  let L := K*2^(5/4:ℝ)/c
  refine ⟨max K L,N+1,k1.trans (le_max_left ..),by omega,?_,?_⟩
  · intro s t st
    exact (up s t st).trans (mul_le_mul_of_nonneg_right (le_max_left ..)
      (ratio_pos (by omega) s).le)
  intro s t nt st
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (ch_nn s t))
  unfold L
  rw [div_mul_eq_mul_div,le_div_iff₀ cp,mul_comm (ratio s t)]
  exact charge_lower k1 up (by omega) (hn t (by omega)) st

namespace Rates
variable {K : ℝ} {N : ℕ} (H : Rates K N)
include H

theorem positive (nt : N ≤ t) (st : s < t) : 0 < charge s t :=
  pos_of_mul_pos_right ((ratio_pos (by omega) s).trans_le (H.lower nt st))
    (zero_le_one.trans H.k1)

theorem gap (nt : N ≤ t) (sm : s < m) (mn : m ≤ n) (gap : n ≤ 32*m) (nt' : n < t) :
    charge s m * charge n t ≤ (K^3 * 33^(5/4:ℝ)) * charge s t := by
  have kp := zero_lt_one.trans_le H.k1
  have mp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have le : ratio s m * ratio n t ≤ (33:ℝ)^(5/4:ℝ) * ratio s t := by
    unfold ratio
    rw [← mul_rpow (by positivity) (by positivity),← mul_rpow (by norm_num) (by positivity)]
    apply rpow_le_rpow (by positivity) _ (by norm_num)
    rw [← mul_div_assoc,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [div_mul_eq_mul_div,div_le_iff₀ mp,mul_assoc (33:ℝ),mul_left_comm (33:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast (show n+1 ≤ 33*m by omega)
  calc
    _ ≤ K * ratio s m * (K * ratio n t) :=
      mul_le_mul (H.upper sm) (H.upper nt') (ch_nn ..)
        ((ch_nn ..).trans (H.upper sm))
    _ = K^2*(ratio s m * ratio n t) := by ring
    _ ≤ K^2*(33^(5/4:ℝ) * (K * charge s t)) :=
      mul_le_mul_of_nonneg_left (le.trans (mul_le_mul_of_nonneg_left
        (H.lower nt (by omega)) (by positivity))) (by positivity)
    _ = _ := by ring

end Rates
#print axioms rates
#print axioms Rates.gap
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
