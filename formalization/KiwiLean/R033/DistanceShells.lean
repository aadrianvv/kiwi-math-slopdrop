import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
/-! Width-one shells centered anywhere in a finite Kac window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set Real
def distanceZone (t s:ℝ):ℕ:=⌊|t-s|⌋₊
def cutoffZone (a b s:ℝ):ℕ:=⌈|log a|+|log b|+|s|+1⌉₊+1
theorem zone_below_cutoff {a b t:ℝ} (ha:0<a) (hb:0<b) (ba:a≤exp t) (bb:exp t≤b) (s:ℝ):
    distanceZone t s<cutoffZone a b s:=by
  have g : ((distanceZone t s:ℕ):ℝ)≤|t-s|:=Nat.floor_le (abs_nonneg _)
  have low:log a≤t:=(log_le_iff_le_exp ha).mpr ba
  have high:t≤log b:=(le_log_iff_exp_le hb).mpr bb
  have l:|t|≤|log a|+|log b|:=abs_le.mpr ⟨by linarith only [low,neg_abs_le (log a),abs_nonneg (log b)],by linarith only [high,le_abs_self (log b),abs_nonneg (log a)]⟩
  have top:=Nat.le_ceil (|log a|+|log b|+|s|+1)
  have z:((distanceZone t s:ℕ):ℝ)≤(⌈|log a|+|log b|+|s|+1⌉₊:ℝ):=by linarith only [g,abs_sub t s,l,top]
  exact Nat.lt_succ_of_le (by exact_mod_cast z)
theorem zone_interval {s t:ℝ}{j:ℕ}(eq:distanceZone t s=j):
    (t≤s→t∈Icc (s-j-1) (s-j-1+1)) ∧ (s≤t→t∈Icc (s+j) (s+j+1)):=by
  have low:((distanceZone t s:ℕ):ℝ)≤|t-s|:=Nat.floor_le (abs_nonneg _)
  have high:|t-s|<(distanceZone t s:ℝ)+1:=Nat.lt_floor_add_one _
  rw [eq] at low high
  constructor
  · intro h
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at low high
    exact ⟨by linarith only [high],by linarith only [low]⟩
  · intro h
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at low high
    exact ⟨by linarith only [low],by linarith only [high]⟩
theorem zone_wall_upper {η:ℝ} (h:0≤η) (s t:ℝ):exp (-η*|t-s|)≤(exp (-η))^(distanceZone t s):=by
  rw [←exp_nat_mul]
  have low:((distanceZone t s:ℕ):ℝ)≤|t-s|:=Nat.floor_le (abs_nonneg _)
  apply exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_left low h]
#print axioms zone_below_cutoff
#print axioms zone_interval
end KiwiLean.R033
