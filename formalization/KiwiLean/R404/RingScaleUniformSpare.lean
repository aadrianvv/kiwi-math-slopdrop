import KiwiLean.R404.RingUniformTipArms
/-! For every desired cost there is ONE enlargement factor, valid at EVERY
fixed small packet width, every rough simply connected board, and every
point on its normalized boundary. The mesh threshold may depend on width.
This is the quantifier order needed for absorption over dyadic packet scales. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Filter MeasureTheory Metric Real Cardy Boundary KiwiLean.R404.Triangular
open scoped Topology
theorem single_ratio_for_small_spare (rings:RingGap){ep:ℝ}(pos:0<ep):
 ∃c:ℝ,1≤c ∧ ∀h:ℝ,0<h→c*h≤1/100→∃M:ℝ,∀{V:Set Site},Domain V→M≤radius V→∀(D:Pointed V)(t:ℝ),
    (siteLaw critical).real (arm V (D.tipDist t) h (c*h))<ep:=by
 obtain ⟨A,β,L,p,_ap,bp,pp,p1,gap⟩:=rings
 obtain ⟨n,cut⟩:=((tendsto_pow_atTop_nhds_zero_of_lt_one pp.le p1).eventually (gt_mem_nhds pos)).exists
 let c:ℝ:=2*32^n
 have cp:1≤c:=by dsimp only [c];nlinarith only [one_le_pow₀ (show (1:ℝ)≤32 by norm_num) (n:=n)]
 refine ⟨c,cp,?_⟩
 intro h hp room
 have f:Tendsto (fun m:ℝ=>A*m^(-β)) atTop (𝓝 0):=by
   simpa only [mul_zero] using (tendsto_rpow_neg_atTop bp).const_mul A
 have g:Tendsto (fun m:ℝ=>2*(tileConstant*m^(-holder))) atTop (𝓝 0):=by
   simpa only [mul_zero] using ((tendsto_rpow_neg_atTop holder_pos).const_mul tileConstant).const_mul (2:ℝ)
 obtain ⟨K,both⟩:=eventually_atTop.mp ((f.eventually_lt_const (show 0<2*h by positivity)).and (g.eventually_lt_const hp))
 refine ⟨max L K,?_⟩
 intro V dom vm D t
 have small:=both (radius V) ((max_le_iff.mp vm).2)
 have mesh:2*localError tileConstant holder V≤(2*h)/2:=by
   dsimp only [localError];linarith only [small.2]
 have start:h≤(2*h)/2:=by linarith
 have fits:(32:ℝ)^n*(2*h)≤c*h:=by dsimp only [c];ring_nf;exact le_rfl
 refine (arm_geometric dom.1 (D.tipDist_mesh t) (show 0<2*h by positivity) mesh start pp.le ?_ n fits).trans_lt cut
 intro s lo hi
 rw [tip_dist_eq]
 exact gap V dom (D.repoint t) ((max_le_iff.mp vm).1) s (small.1.le.trans lo) (hi.trans room)
#print axioms single_ratio_for_small_spare
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
