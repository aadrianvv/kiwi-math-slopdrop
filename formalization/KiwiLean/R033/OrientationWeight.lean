import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
noncomputable section
namespace KiwiLean.R033
open Finset Real
def physicalTerminal (flip:Bool)(i:Fin 4):Bool:=if flip then decide (i.val < (2 : ℕ)) else decide ((2 : ℕ) ≤ i.val)

def orientationWeight (flip:Bool)(i:Fin 4):ℝ:=if physicalTerminal flip i then (1/2:ℝ) else 5/2
theorem orientation_weight_total (flip:Bool):(∑i:Fin 4,orientationWeight flip i)=6:=by
  cases flip <;>norm_num [Fin.sum_univ_four,orientationWeight,physicalTerminal]
theorem orientation_price_identity (flip:Bool){u:ℝ}(up:0<u)(C a:ℝ):
    (∏i:Fin 4,C*u^(orientationWeight flip i*a))=C^4*u^(6*a):=by
  rw [Finset.prod_mul_distrib]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  congr 1
  simp_rw [Real.rpow_def_of_pos up]
  rw [←Real.exp_sum]
  congr 1
  calc (∑i:Fin 4,Real.log u*(orientationWeight flip i*a))=
      Real.log u*((∑i:Fin 4,orientationWeight flip i)*a):=by rw [Finset.sum_mul,Finset.mul_sum]
       _ = _:=by rw [orientation_weight_total]
#print axioms orientation_price_identity
end KiwiLean.R033
