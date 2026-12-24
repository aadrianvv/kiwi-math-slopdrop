import KiwiLean.R033.AtomMass
import KiwiLean.R033.GeometricRenewal
import Mathlib.Probability.IdentDistrib
/-! Remove the nonzero-leading-coefficient restriction for the literal Kac
no-real-root event. The leading-term-only prefactor assumption in the final
transfer is explicit; no Gaussian or universality theorem is presumed. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory Topology
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]

def leadingAvoid (a:ℕ→Ω→ℝ) (k:ℕ):Set Ω := (zeroAt a (2*k))ᶜ ∩ avoidAt a (2*k+1)
def atom (μ:Measure Ω) (a:ℕ→Ω→ℝ):ℝ := μ.real (zeroAt a 0)

theorem atom_lt_one {a:ℕ→Ω→ℝ} (m:Measurable (a 0)) (v:Var[a 0;μ]≠0):atom μ a<1:=by
  have p:atom μ a ≤ 1:=by
    simpa only [atom,probReal_univ] using (measureReal_mono (μ:=μ) (subset_univ (zeroAt a 0)))
  refine lt_of_le_of_ne p ?_
  intro h
  have eq:μ (zeroAt a 0)=1 := (ENNReal.toReal_eq_one_iff _).1 h
  have aeZero : a 0 =ᵐ[μ] 0 := (mem_ae_iff_prob_eq_one (m (measurableSet_singleton (0:ℝ)))).2 eq
  exact v ((variance_congr aeZero).trans (variance_zero μ))

theorem iid_degree_recursion {a:ℕ→Ω→ℝ} (indep:iIndepFun a μ) (ma:∀i,Measurable (a i))
    (iid:∀i,IdentDistrib (a i) (a 0) μ μ) (k:ℕ) :
    μ.real (avoidAt a (2*(k+1)+1)) =
      μ.real (leadingAvoid a (k+1)) + atom μ a ^ 2 * μ.real (avoidAt a (2*k+1)) := by
  let d:=2*k+1
  have h:=exact_degree_drop indep ma k
  change μ (avoidAt a (d+2))=_ at h
  have Z (i:ℕ) : μ (zeroAt a i)=μ (zeroAt a 0):=(iid i).measure_mem_eq (measurableSet_singleton 0)
  rw [Z d,Z (d+1)] at h
  have e:=congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (measure_ne_top _ _) (by finiteness),ENNReal.toReal_mul,ENNReal.toReal_mul] at e
  have j:2*(k+1)=d+1:=by dsimp [d];omega
  unfold leadingAvoid atom
  rw [j,show d+1+1=d+2 by omega]
  exact e.trans (by dsimp only [d,measureReal_def];ring)

theorem no_root_prefactor_from_leading {a:ℕ→Ω→ℝ} (indep:iIndepFun a μ) (ma:∀i,Measurable (a i))
    (iid:∀i,IdentDistrib (a i) (a 0) μ μ) (v:Var[a 0;μ]≠0) (β B:ℝ)
    (lead:Tendsto (fun k=>degreeWeight β k * μ.real (leadingAvoid a k)) atTop (𝓝 B)) :
    Tendsto (fun k=>degreeWeight β k * μ.real (avoidAt a (2*k+1))) atTop (𝓝 (B/(1-atom μ a^2))) := by
  have hn:0≤atom μ a:=measureReal_nonneg
  have hu:=atom_lt_one (ma 0) v
  apply weighted_renewal (fun k=> μ.real (avoidAt a (2*k+1))) (fun k=>μ.real (leadingAvoid a k))
  · rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_pos (sub_pos.mpr hu) (by linarith : 0<1+atom μ a)]
  · exact iid_degree_recursion indep ma iid
  · exact lead
#print axioms atom_lt_one
#print axioms iid_degree_recursion
#print axioms no_root_prefactor_from_leading
end KiwiLean.R033
