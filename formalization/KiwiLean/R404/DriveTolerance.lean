import KiwiLean.R404.DriveCharges

/-! Choose an outer layer before the clipping parameter. For
each fixed positive clipping parameter the remaining deterministic
and probabilistic costs are small on all large domains. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Transform.Radial

def baseError (d T ρ K A u : ℝ) :=
  ρ + π/d*(2*u^2) + slack d ρ u K + A*u*T/(d/10)^2

def outerPrice (r h : ℝ) := 3 * edgeConstant * (3*r)^(1/3:ℝ) / h

theorem layer_choice {h η : ℝ} (ηp : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ 3*r ≤ 1 ∧ outerPrice r h < η := by
  have ct : Continuous (fun r => outerPrice r h) := by
    unfold outerPrice
    exact (continuous_const.mul ((continuous_const.mul continuous_id).rpow_const
      (fun _ => Or.inr (by norm_num)))).div_const _
  have small : outerPrice 0 h < η := by
    simpa [outerPrice,Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)] using ηp
  have low : ∀ᶠ r in 𝓝[>] (0:ℝ), outerPrice r h < η :=
    (ct.continuousWithinAt.tendsto).eventually_lt_const small
  have pos : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,p,q,w⟩ := (pos.and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3))).and low)).exists
  exact ⟨r,p,by change r < 1/3 at q;linarith,w⟩

theorem affordable {r d T K A C q b h η : ℝ} (qp : 0 < q) (bp : 0 < b)
    (rp : 0 < r) (dp : 0 < d) (dr : d ≤ r/10) (small : outerPrice r h < η) :
    ∀ᶠ R in atTop, 1 ≤ R ∧ T < log R/2 ∧ R^(-q) ≤ r ∧
      2*K*mesh (R^(-q)) ≤ d/10 ∧ baseError d T (r/10) K A (mesh (R^(-q))) ≤ r/2 ∧
      (π/d*(4*K*C*(1+1/q))*R ^ (-Transform.Stop.rate q b))/(r/2) +
      (3 * edgeConstant * (3*r)^(1/3:ℝ) +
        size 1 ^ 4 * (2*C^2*(1+1/q)*R ^ (-Transform.Stop.rate q b)))/h < η := by
  let f := fun x : ℝ => (π/d*(4*K*C*(1+1/q))*x)/(r/2) +
    (3 * edgeConstant * (3*r)^(1/3:ℝ) + size 1 ^ 4 * (2*C^2*(1+1/q)*x))/h
  have cf : Continuous f := by unfold f;fun_prop
  have good : f 0 < η := by simpa [outerPrice,f] using small
  have limit := cf.continuousAt.tendsto.comp
    (tendsto_rpow_neg_atTop (Transform.Stop.rate_pos qp bp))
  have tiny := tendsto_rpow_neg_atTop qp
  have m : Tendsto (fun R : ℝ => mesh (R^(-q))) atTop (𝓝 0) := by
    simpa [mesh] using tiny.pow 10
  have layer : Tendsto (fun R : ℝ => 2*K*mesh (R^(-q))) atTop (𝓝 0) := by
    simpa using m.const_mul (2*K)
  have cb : Continuous (baseError d T (r/10) K A) := by
    unfold baseError slack
    fun_prop
  have free : baseError d T (r/10) K A 0 < r/2 := by
    simp [baseError,slack]
    linarith
  filter_upwards [eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually
    (eventually_gt_atTop (2*T)),tiny.eventually_lt_const rp,
    layer.eventually_lt_const (by positivity : 0 < d/10),
    (cb.continuousAt.tendsto.comp m).eventually_lt_const free,limit.eventually_lt_const good]
    with R a l c e g v
  exact ⟨a,by linarith only [l],c.le,e.le,g.le,v⟩

#print axioms affordable

end
end KiwiLean.R404.Triangular.Drive
