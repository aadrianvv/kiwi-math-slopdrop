import KiwiLean.P4b.OrthantEnergy
import KiwiLean.P4b.GaussianModel
/-! Compact-window positivity for the actual stationary sech process.
Uses the same one-column Gaussian shift as P4b.LampertiSurvival,
without identifying the sech kernel with a fractional-Brownian kernel. -/
set_option autoImplicit false
set_option maxHeartbeats 130000
noncomputable section
namespace KiwiLean.R033
open Filter MeasureTheory ProbabilityTheory Set Real KiwiLean.P4b KiwiLean.P4b.Gauss
open scoped ENNReal ProbabilityTheory Topology
theorem orthant_column_cost {ι:Type*} [Fintype ι] {μ:Measure (ι→ℝ)}
    {A:ι→ι→ℝ} (h:Centered μ A) (j:ι) (hd:A j j=1) {a m C:ℝ} (ha:0 < a)
    (hm:0≤m) (hC:0≤C) (hl:∀i,a≤A i j):
    Orthant id μ (fun _=>m)^2 ≤ exp ((((m+C)/a))^2)*Orthant id μ (fun _=>-C):=by
  classical
  let := h.law.isProbabilityMeasure
  obtain ⟨M,hM,he⟩:=gaussian_factor h.law h.mean h.covar
  rw [Measure.map_id] at he
  let v : ι→ℝ := fun i=>if i=j then ((m+C)/a) else 0
  have hc (i:ι):action A v i=((m+C)/a)*A i j:=by simp [v,action]
  have hv : energy A v=(((m+C)/a))^2:=by simp [energy,hc,v,hd,sq]
  have hm' : (fun _=>m)-action A v≤(fun _=>-C):=by
    intro i;change m-action A v i≤-C;rw [hc]
    suffices m+C≤((m+C)/a)*A i j by linarith only [this]
    exact (div_mul_cancel₀ _ ha.ne').symm.trans_le (mul_le_mul_of_nonneg_left (hl i) (div_nonneg (add_nonneg hm hC) ha.le))
  have hg:=gram_shift hM (fun _=>m) v
  rw [hv,orthant_law (show AEMeasurable (applyRows M) (normal ι) by fun_prop),←he] at hg
  refine hg.trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (exp_pos _).le)
  exact fun _ hh=>le_trans hh hm'

#print axioms orthant_column_cost
end KiwiLean.R033
