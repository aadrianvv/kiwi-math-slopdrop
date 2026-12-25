import KiwiLean.R404.RingUniformTipArms
/-! # A single relative gate width works at every fixed macroscopic boundary scale
The scale threshold M may depend on the outer radius b, but the ratio K may not.
This distinction is essential before colouring the overlapping enlarged
packets: only a fixed finite number of packet colours can then be needed. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set MeasureTheory Filter Metric Real Cardy Boundary KiwiLean.R404.Triangular
open scoped Topology
theorem uniform_relative_tip_arm (rings:RingGap) {η:ℝ} (pos:0<η):
    ∃K:ℝ,1≤K ∧ ∀b:ℝ,0<b→b≤1/100→∃M:ℝ,∀{V:Set Site},Domain V→M≤radius V→
      ∀(D:Pointed V)(t:ℝ),(siteLaw critical).real (arm V (D.tipDist t) (b/K) b)<η:=by
  obtain ⟨A,β,L,p,_,bp,pp,p1,gap⟩:=rings
  obtain ⟨n,hn⟩:=((tendsto_pow_atTop_nhds_zero_of_lt_one pp.le p1).eventually (gt_mem_nhds pos)).exists
  let k:ℝ:=32^n
  have kp:0<k:=pow_pos (by norm_num) _
  have ge:1≤k:=one_le_pow₀ (by norm_num : (1:ℝ)≤32)
  refine ⟨2*k,by linarith only [ge],?_⟩
  intro b bpos small
  let h:=b/k
  have hp:0<h:=div_pos bpos kp
  have f:Tendsto (fun m:ℝ=>A*m^(-β)) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop bp).const_mul A
  have g:Tendsto (fun m:ℝ=>2*(tileConstant*m^(-holder))) atTop (𝓝 0):=by
    simpa only [mul_zero] using ((tendsto_rpow_neg_atTop holder_pos).const_mul tileConstant).const_mul (2:ℝ)
  obtain ⟨M,ok⟩:=eventually_atTop.mp ((f.eventually (gt_mem_nhds hp)).and (g.eventually (gt_mem_nhds (half_pos hp))))
  refine ⟨max M L,?_⟩
  intro V dom size D t
  obtain ⟨price,mesh⟩:=ok (radius V) ((max_le_iff.mp size).1)
  apply (arm_geometric dom.1 (D.tipDist_mesh t) hp mesh.le _ pp.le _ n _).trans_lt hn
  · dsimp [h];apply le_of_eq;field_simp [kp.ne']
  · intro r hr hr';rw [tip_dist_eq]
    exact gap V dom (D.repoint t) ((max_le_iff.mp size).2) r (price.le.trans hr) (hr'.trans small)
  dsimp only [h];change k*(b/k)≤b;exact (mul_div_cancel₀ b kp.ne').le
#print axioms uniform_relative_tip_arm
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed

