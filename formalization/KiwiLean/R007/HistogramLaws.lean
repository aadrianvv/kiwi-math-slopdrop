import KiwiLean.R007.GeometricArrays
import Mathlib.Probability.Independence.Basic
/-! Genuine coordinate independence, marginals and the manuscript's
exponential upper tails for every M>0 and every positive height. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
open MeasureTheory ProbabilityTheory Set
theorem wing_independent (q:Tilt)(d:ℕ):
    iIndepFun (fun (i:Fin d)(a:Fin d→ℕ)=>a i) (wingLaw q d) :=
  iIndepFun_pi (μ:=fun i:Fin d=>geometricMeasure (geomSuccess q i.val)) (X:=fun _=>id)
    (fun _=>aemeasurable_id)
theorem wings_independent (q:Tilt)(d:ℕ):
    IndepFun Prod.fst Prod.snd (pairLaw q d) :=
  indepFun_prod (μ:=wingLaw q d) (ν:=wingLaw q d) measurable_id measurable_id
theorem wing_marginal (q:Tilt){d:ℕ}(i:Fin d):
    (wingLaw q d).map (fun a=>a i)=geometricMeasure (geomSuccess q i.val) := by
  rw [wingLaw,Measure.pi_map_eval]
  simp
theorem geometric_tail (q:Tilt)(k a:ℕ):
    (geometricMeasure (geomSuccess q k)).real (Ici a)=(q:ℝ)^((k+1)*a) := by
  induction a with
  | zero => simp [measureReal_def]
  | succ a ih =>
    have E:Ici a = ({a}:Set ℕ) ∪ Ici (a+1) := by ext x; simp; omega
    have H:Disjoint ({a}:Set ℕ) (Ici (a+1)) := by simp
    have Z:=measureReal_union (μ:=geometricMeasure (geomSuccess q k)) H MeasurableSet.of_discrete
    rw [←E,ih,scalarAtom] at Z
    rw [Nat.mul_succ,pow_add]
    linarith
def expTilt (M:ℝ)(hM:0<M):Tilt := ⟨Real.exp (-1/M),Real.exp_pos _,by
  rw [Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (by norm_num) hM⟩
theorem geometric_exp_tail (M:ℝ)(hM:0<M)(k a:ℕ):
    (geometricMeasure (geomSuccess (expTilt M hM) k)).real (Ici a) =
      Real.exp (-((k:ℝ)+1)*a/M) := by
  rw [geometric_tail]
  change Real.exp (-1/M)^((k+1)*a)=_
  rw [←Real.exp_nat_mul]
  congr 1
  push_cast
  ring
#print axioms wing_independent
#print axioms wings_independent
#print axioms wing_marginal
#print axioms geometric_exp_tail
end KiwiLean.R007