import KiwiLean.R033.DyadicLevels
import KiwiLean.R033.SharpFourConfig
/-! An error configuration separates the deterministic baseline from the
exceptional dyadic labels; atoms at exact dyadic thresholds belong to
exactly their upper bin. Works for uniform/nonuniform profiles. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
def selectedLevels {ι:Type*}[Fintype ι](v:ι→Option ℕ):Finset ι:=Finset.univ.filter (fun i=>(v i).isSome)
def levelUpper {ι:Type*}(v:ι→ℝ)(c:ι→Option ℕ)(i:ι):ℝ:=match c i with
  | none=>0
  | some k=>3*(2:ℝ)^(k+1)*v i
theorem level_upper_pos {ι:Type*}(v:ι→ℝ)(vp:∀i,0<v i)(c:ι→Option ℕ)(i:ι):
    0≤levelUpper v c i:=by unfold levelUpper;split <;>first|exact le_rfl|exact mul_nonneg (by positivity) (vp i).le

theorem dyad_configured_wall {ι:Type*}[Fintype ι](E v:ι→ℝ)(vp:∀i,0<v i)(c:ι→Option ℕ)
    (eq:∀i,dyadBin (v i) (E i)=c i)(u:ι→Fin 4→ℝ)(a:Fin 4)(t:ℝ):
    sharpAdded univ (fun i=>3*E i) u a t≤
      sharpAdded univ (fun i=>3*v i) u a t+sharpAdded (selectedLevels c) (levelUpper v c) u a t:=by
  classical
  unfold sharpAdded selectedLevels
  rw [Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have P:0≤blockProfile (u i a) t:=(blockProfile_positive ..).le
  cases h:c i with
  | none=>
    have H:=((dyadBin_eq_none (vp i)).mp ((eq i).trans h)).le
    simp only [Option.isSome_none,Bool.false_eq_true,ite_false,add_zero]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H (by norm_num)) P
  | some k=>
    have H:=((dyadBin_eq_some (vp i) k).mp ((eq i).trans h)).2.le
    simp only [h,Option.isSome_some,ite_true,levelUpper]
    have V:0≤3*v i*blockProfile (u i a) t:=mul_nonneg (mul_nonneg (by norm_num) (vp i).le) P
    exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left H (by norm_num:0≤(3:ℝ))).trans_eq (mul_assoc ..).symm) P).trans (le_add_of_nonneg_left V)
#print axioms dyad_configured_wall
end KiwiLean.R033
