import KiwiLean.S0009.TraceLaw
import Mathlib.MeasureTheory.Measure.WithDensity

/-! Exact stopped change of drift at a fixed horizon. The
continuation is sampled at a geometric terminal time. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter MeasureTheory
open scoped Topology
open scoped ENNReal

def fairCoin : Coin where
  up := 1/2
  down := 1/2
  un := by norm_num
  dn := by norm_num
  total := by norm_num

lemma fair_ticket (w : Word) : fairCoin.ticket w = (1/2)^w.length := by
  induction w with
  | nil => simp
  | cons b w h =>
    rw [Coin.ticket_cons,h,List.length_cons,pow_succ']
    simp [fairCoin]

lemma fair_duration (n : ℕ) : fairCoin.law (duration n) = 1 := by
  rw [Coin.length_law]
  norm_num [fairCoin]

namespace Tilt
variable (V : Tilt)

lemma killed_ticket (w : Word) :
    V.killed.ticket w = V.survival^w.length*fairCoin.ticket w := by
  have E : V.killed.up = V.survival/2 := by rw [←V.survival_eq];change _ = (_+V.killed.up)/2;ring
  have F : V.killed.down = V.survival/2 := E
  induction w with
  | nil => simp
  | cons b w h =>
    rw [Coin.ticket_cons,Coin.ticket_cons,List.length_cons,pow_succ,h,E,F]
    simp only [fairCoin,ite_self]
    ring

lemma killed_length {A : Set Word} {n : ℕ} (h : A ⊆ duration n) :
    V.killed.law A = ENNReal.ofReal (V.survival^n) * fairCoin.law A := by
  rw [Coin.full,Coin.full,←ENNReal.tsum_mul_left]
  refine tsum_congr fun w => ?_
  rw [killed_ticket,show w.val.length = n from h w.property,
    ENNReal.ofReal_mul (pow_pos V.survival_pos n).le]

def stopped (h : ℕ) := (V.through h).prod V.experiment
instance stopped_prob (h : ℕ) : IsProbabilityMeasure (V.stopped h) := by
  unfold stopped
  infer_instance

lemma stopped_law (h : ℕ) (W : Set Word) :
    ENNReal.ofReal (V.r^h) * V.stopped h (appendEvent W) =
      ENNReal.ofReal (1-V.survival)*V.killed.law (W ∩ (join (pass h) univ)) := by
  have T := V.killed.trace_law (B := univ) (pass_stop h) W
  rw [Measure.restrict_univ,V.scaled_pass,Measure.prod_smul_left,Measure.smul_apply,smul_eq_mul] at T
  rw [stopped,experiment,Measure.prod_smul_right,Measure.smul_apply,smul_eq_mul,
    mul_left_comm,T]

def fee (h n : ℕ) := V.r^h / (V.survival^n * (1-V.survival))

lemma fee_pos (h n : ℕ) : 0 < V.fee h n :=
  div_pos (pow_pos V.rp h) (mul_pos (pow_pos V.survival_pos n) (sub_pos.mpr V.survival_lt))

theorem stopped_price (h : ℕ) {W : Set Word} {n : ℕ} (b : W ⊆ duration n) :
    fairCoin.law.real (W ∩ (join (pass h) univ)) = V.fee h n * (V.stopped h).real (appendEvent W) := by
  have G := congrArg ENNReal.toReal (V.stopped_law h W)
  have S := V.survival_pos
  have Q := sub_pos.mpr V.survival_lt
  rw [V.killed_length (inter_subset_left.trans b)] at G
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_pos V.rp h).le,
    ENNReal.toReal_ofReal (pow_pos S n).le,ENNReal.toReal_ofReal Q.le] at G
  rw [fee,div_mul_eq_mul_div,eq_div_iff (mul_pos (pow_pos S n) Q).ne']
  unfold Measure.real
  linarith

end Tilt
end KiwiLean.S0009
