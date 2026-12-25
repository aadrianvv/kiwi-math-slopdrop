import KiwiLean.R404.RingRoughChartSpace

/-! The retained fraction is chosen after the source board. The
magnification M/(t N) keeps even a source of relative size one in
the allowed window, with room below its strict upper endpoint. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Set Filter MeasureTheory Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Topology

theorem source_chart_control {V : Set Site} (D : DiskMap V) {N d : ℝ} (np : 0 < N)
    (dp : 0 < d) :
    ∃ η : ℝ, 0 < η ∧ ∀ t ∈ Icc (1/2:ℝ) 1, |1-t| < η →
      ∀ z ∈ closedBall (0:ℂ) 1, ∀ v ∈ closedBall (0:ℂ) 1, dist v z < η →
        dist (D.map z/(N:ℂ)) (D.map v/((t:ℂ)*N)) ≤ panelMargin d := by
  let S := Icc (1/2:ℝ) 1 ×ˢ closedBall (0:ℂ) 1
  let F := fun p : ℝ × ℂ => D.map p.2 / ((p.1:ℂ)*N)
  have cont : ContinuousOn F S := by
    have hc := D.regular.2
    rw [closure_ball _ one_ne_zero] at hc
    refine (hc.comp continuous_snd.continuousOn (fun p hp => hp.2)).div
      (by unfold S; fun_prop) ?_
    intro p hp
    have pp : 0 < p.1 := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hp.1.1
    exact mul_ne_zero (by exact_mod_cast pp.ne') (by exact_mod_cast np.ne')
  have compact : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨η,ep,pay⟩ := Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous cont) _ (panel_margin_pos dp)
  refine ⟨η,ep,?_⟩
  intro t ht et z hz v hv near
  have cmp := pay (1,z) (show (1,z) ∈ S from ⟨⟨by norm_num,le_rfl⟩,hz⟩)
    (t,v) (show (t,v) ∈ S from ⟨ht,hv⟩) (by
      rw [Prod.dist_eq,max_lt_iff]
      exact ⟨et,(dist_comm z v).trans_lt near⟩)
  simpa only [F,Complex.ofReal_one,one_mul] using cmp.le

theorem source_fraction {V : Set Site} (D : DiskMap V) {N d ε : ℝ}
    (np : 0 < N) (upper : radius V < 2*N) (dp : 0 < d) (ep : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ radius V/(t*N) < 2 ∧
      (radius V/(t*N))^(5/4:ℝ) < (radius V/N)^(5/4:ℝ)+ε ∧
      ∀ z ∈ closedBall (0:ℂ) 1, ∀ v ∈ closedBall (0:ℂ) 1, dist v z*d ≤ 3*(1-t) →
        dist (D.map z/(N:ℂ)) (D.map v/((t:ℂ)*N)) ≤ panelMargin d := by
  obtain ⟨η,hp,step⟩ := source_chart_control D np dp
  have size : Tendsto (fun t : ℝ => radius V/(t*N)) (𝓝[<] 1) (𝓝 (radius V/N)) := by
    have lim : ContinuousAt (fun t : ℝ => radius V/(t*N)) 1 :=
      continuousAt_const.div (continuousAt_id.mul continuousAt_const)
        (show (1:ℝ)*N ≠ 0 from mul_ne_zero one_ne_zero np.ne')
    simpa only [one_mul] using lim.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))
  have factor := size.rpow_const (p:=5/4) (Or.inl (div_pos D.pos np).ne')
  have low : ∀ᶠ t : ℝ in 𝓝[<] 1, max (1/2) (max (1-η) (1-η*d/3)) < t :=
    (eventually_gt_nhds (by
      rw [max_lt_iff,max_lt_iff]
      exact ⟨by norm_num,by linarith only [hp],by linarith only [mul_pos hp dp]⟩)).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨t,lo,hi,scale,small⟩ := (low.and ((size.eventually_lt_const
    ((div_lt_iff₀ np).mpr upper)).and ((factor.eventually_lt_const
      (lt_add_of_pos_right _ ep)).and self_mem_nhdsWithin))).exists
  have t1 : t < 1 := small
  obtain ⟨half,top⟩ := max_lt_iff.mp lo
  obtain ⟨near,fine⟩ := max_lt_iff.mp top
  refine ⟨t,by linarith only [half],t1,hi,scale,?_⟩
  intro z hz v hv close
  exact step t ⟨half.le,t1.le⟩ (by rw [abs_of_pos (sub_pos.mpr t1)]; linarith only [near])
    z hz v hv (lt_of_mul_lt_mul_right (by linarith only [close,fine]) dp.le)

#print axioms source_fraction
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
