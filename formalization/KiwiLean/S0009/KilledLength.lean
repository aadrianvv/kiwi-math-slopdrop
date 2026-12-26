import KiwiLean.S0009.Reach
import Mathlib.Analysis.SpecialFunctions.Exp

/-! A killed excursion of scaled duration at least 4x has
exponentially smaller probability than a peak of height x. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt
variable (V : Tilt)

lemma survival_speed : V.survival^2 + V.speed^2 = 1 := by
  unfold speed survival
  field_simp
  ring

lemma survival_bound : V.survival ≤ exp (-(V.speed^2)/2) := by
  linarith [V.survival_speed,sq_nonneg (1-V.survival),add_one_le_exp (-(V.speed^2)/2)]

lemma length_price (n : ℕ) :
    V.experiment.real {w : Word | n ≤ w.length} = V.survival^n := by
  have E : {w : Word | n ≤ w.length} = join (duration n) univ := by
    ext w
    constructor
    · intro h
      exact ⟨w.take n,by simp [duration,min_eq_left (show n ≤ w.length from h)],w.drop n,
        mem_univ _,List.take_append_drop _ _⟩
    rintro ⟨u,hu,v,_,rfl⟩
    simpa only [mem_ofPred_eq,List.length_append,show u.length = n from hu]
      using Nat.le_add_right n v.length
  rw [E,measureReal_def,V.before_kill (duration_stop _),Coin.length_law,V.survival_eq,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal V.survival_pos.le]

def Long (V : Tilt) (x : ℝ) : Set Word := {w | 4*x ≤ w.length*V.speed^2}

theorem long_tail (x : ℝ) : V.experiment.real (V.Long x) ≤ exp (-(2*x)) := by
  let n := ⌈4*x/V.speed^2⌉₊
  have S := V.speed_pos
  have P := sq_pos_of_pos S
  have E : V.Long x = {w : Word | n ≤ w.length} := by
    ext w
    simp only [Long,mem_ofPred_eq,n,Nat.ceil_le,div_le_iff₀ P]
  rw [E,V.length_price]
  apply (pow_le_pow_left₀ V.survival_pos.le V.survival_bound n).trans
  rw [←Real.exp_nat_mul,exp_le_exp]
  linarith [(div_le_iff₀ P).mp (show 4*x/V.speed^2 ≤ n from Nat.le_ceil _)]

end Tilt
end KiwiLean.S0009
