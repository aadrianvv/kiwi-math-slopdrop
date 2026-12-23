import KiwiLean.S0002.SpeedObservables
import KiwiLean.S0002.VelocityLocalization

/-! Measurability and integrability of ambient moving-frame Taylor terms
which use the true (not normalized) velocity of an arbitrary AC curve. -/
namespace KiwiLean.S0002.PhysicalFourier
noncomputable section
open Real Set Spectral Pullback MeasureTheory Metric
open scoped InnerProductSpace Interval

theorem ambient_observable_integrable (c : RoundSpeedLoop E) (Q : ℝ×(E×E)→ℝ) (cq : Continuous Q) :
    IntervalIntegrable (fun t ↦ Q (t,c.curve t,deriv c.curve t)) volume 0 period := by
  let K := Icc (0:ℝ) period ×ˢ (closedBall (0:E) 1 ×ˢ closedBall (0:E) c.speed)
  have kc : IsCompact K := isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨B,hB⟩ := kc.exists_bound_of_continuousOn cq.continuousOn
  have p : 0≤period := by positivity
  have cm : AEStronglyMeasurable c.curve dμ := (c.ac.continuousOn.mono (by
    rw [uIcc_of_le p];exact Ioc_subset_Icc_self)).aestronglyMeasurable (μ:=volume) measurableSet_Ioc
  have sm : AEStronglyMeasurable (fun t ↦ (t,c.curve t,deriv c.curve t)) dμ :=
    stronglyMeasurable_id.aestronglyMeasurable.prodMk (cm.prodMk (stronglyMeasurable_deriv c.curve).aestronglyMeasurable)
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le p).mpr
  apply (integrable_const B).mono' (cq.comp_aestronglyMeasurable sm)
  filter_upwards [c.speed_ae,ae_restrict_mem measurableSet_Ioc] with t ht ht0
  exact hB _ ⟨⟨ht0.1.le,ht0.2⟩,by simp [mem_closedBall,dist_zero_right,c.unit],by simp [mem_closedBall,dist_zero_right,ht]⟩

#print axioms ambient_observable_integrable
end
end KiwiLean.S0002.PhysicalFourier
