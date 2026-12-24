import KiwiLean.R007.ExponentialMoments
import KiwiLean.R007.RoundingMSE
import Mathlib.Probability.Independence.InfinitePi
/-! Unconditioned left endpoint: simultaneous coordinates of the
infinite exponential reference. Exact orthogonality constants for
every finite subset of coordinates, not a Gaussian proxy. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Filter Finset Set

abbrev RefSpace := ℕ→ℝ×ℝ

def refLaw : Measure RefSpace := Measure.infinitePi (fun _:ℕ=>unitExp.prod unitExp)

instance : IsProbabilityMeasure refLaw := by unfold refLaw;infer_instance

def lap (z:ℝ×ℝ):ℝ:=z.1-z.2
@[fun_prop] theorem measurable_lap : Measurable lap := measurable_fst.sub measurable_snd

theorem lap_Lp : MemLp lap 2 (unitExp.prod unitExp) :=
  (unitExp_L2.comp_fst _).sub (unitExp_L2.comp_snd _)

theorem lap_mean : (∫z,lap z ∂unitExp.prod unitExp)=0 := by
  let H:=unitExp_L2.integrable (by norm_num)
  unfold lap
  rw [integral_sub (H.comp_fst _) (H.comp_snd _)]
  exact sub_eq_zero.mpr ((integral_fun_fst (μ:=unitExp) (ν:=unitExp) id).trans (integral_fun_snd (μ:=unitExp) (ν:=unitExp) id).symm)

theorem lap_variance : variance lap (unitExp.prod unitExp)=2 := by
  rw [variance_eq_integral measurable_lap.aemeasurable,lap_mean]
  simp only [sub_zero,lap]
  rw [paired_iid_square unitExp_L2,unitExp_variance,mul_one]

theorem coord_loss_indep (w:ℕ→ℝ) :
    iIndepFun (fun i (z:RefSpace)=>w i*lap (z i)) refLaw :=
  iIndepFun_infinitePi (P:=fun _:ℕ=>unitExp.prod unitExp) (X:=fun i z=>w i*lap z) (by fun_prop)

theorem coordWeightedLp (w:ℕ→ℝ) (i:ℕ):
    MemLp (fun z:RefSpace=>w i*lap (z i)) 2 refLaw :=
  (lap_Lp.const_mul _).comp_measurePreserving (measurePreserving_eval_infinitePi _ i)

theorem coordWeightedMean (w:ℕ→ℝ) (i:ℕ):
    (∫z:RefSpace,w i*lap (z i) ∂refLaw)=0 := by
  have P : MeasurePreserving (Function.eval i) refLaw (unitExp.prod unitExp) := measurePreserving_eval_infinitePi (fun _:ℕ=>unitExp.prod unitExp) i
  calc
    _ = ∫ y:ℝ×ℝ,w i*lap y ∂refLaw.map (Function.eval i) := by
      rw [integral_map P.measurable.aemeasurable (by fun_prop)]
    _ = 0 := by rw [P.map_eq,integral_const_mul,lap_mean,mul_zero]

theorem coordWeightedVar (w:ℕ→ℝ) (i:ℕ):
    variance (fun z:RefSpace=>w i*lap (z i)) refLaw = 2*(w i)^2 := by
  have P : MeasurePreserving (Function.eval i) refLaw (unitExp.prod unitExp) := measurePreserving_eval_infinitePi (fun _:ℕ=>unitExp.prod unitExp) i
  calc
    _ = variance (fun y=>w i*lap y) (unitExp.prod unitExp) := P.variance_fun_comp (f:=fun y=>w i*lap y) (by fun_prop)
    _ = _ := by rw [variance_const_mul,lap_variance];ring

def expBasket (w:ℕ→ℝ) (s:Finset ℕ) (z:RefSpace):ℝ := ∑i∈s,w i*lap (z i)

theorem expBasketLp (w:ℕ→ℝ) (s:Finset ℕ) : MemLp (expBasket w s) 2 refLaw :=
  memLp_finsetSum s fun i _=>coordWeightedLp w i

theorem expBasketMean (w:ℕ→ℝ) (s:Finset ℕ) :
    (∫z,expBasket w s z ∂refLaw)=0 := by
  unfold expBasket
  rw [integral_finsetSum _ (fun i _=>(coordWeightedLp w i).integrable (by norm_num))]
  simp [coordWeightedMean]

theorem expBasketEnergy (w:ℕ→ℝ) (s:Finset ℕ) :
    (∫z, (expBasket w s z)^2 ∂refLaw) = 2*∑i∈s,(w i)^2 := by
  have H := IndepFun.variance_sum (s:=s) (fun i _=>coordWeightedLp w i)
     (fun i _ j _ hij=>(coord_loss_indep w).indepFun hij)
  have E : (∑i∈s,fun z:RefSpace=>w i*lap (z i))=expBasket w s := by
    funext z;simp [expBasket]
  rw [E,variance_eq_integral (expBasketLp _ _).aemeasurable,expBasketMean] at H
  simpa only [sub_zero,coordWeightedVar,mul_sum] using H

#print axioms expBasketEnergy
end KiwiLean.R007.BlockFourier
