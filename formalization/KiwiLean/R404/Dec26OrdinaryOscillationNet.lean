import KiwiLean.R404.Dec26OrdinaryMovingExcursions
import KiwiLean.R404.TriangularShortcutGrid

/-! The number of disjoint time segments making macroscopic progress in
any one original oriented contour is stochastically bounded, uniformly
in its length, the chosen contour, and the mesh in a fixed spatial window.
This is the oscillation input for tightness modulo orientation-preserving
changes of clock, not a claim of uniqueness of the continuum law. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.CCKInterface
open Set MeasureTheory KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical

theorem single_loop_half :
    ∃K:ℕ,1≤K ∧ ∀ (c:Site)(r k:ℕ),20≤r→
      (siteLaw critical).real (oneLoopTrips (6*k) c r (K*r))≤(1/2:ℝ)^k:=by
  obtain ⟨K,hK,price⟩:=critical_boxArm_small (1/2) (by norm_num)
  refine ⟨K,hK,?_⟩
  intro c r k hr
  let V:=boxAround c (K*r+1)
  let A:=roomPortCross V (boxAround c r) (boxAround c (K*r))ᶜ
  have sub:A⊆BoxArm c r (K*r):=by
    rintro w ⟨x,hx,y,hy,path⟩
    exact ⟨x,hx,y,hy,path.mono inter_subset_left⟩
  have cut:=traversals_give_disjoint_witnesses (Nat.le_mul_of_pos_left r hK) c k
  exact ((measureReal_mono (oneLoopTrips_subset _ _ _ _)).trans (measureReal_mono cut)).trans
    ((siteLaw_BK_repeated critical (finite_boxAround c (K*r+1)) (roomPortCross_reads ..)
       (roomPortCross_increasing ..) k).trans (pow_le_pow_left₀ measureReal_nonneg
         ((measureReal_mono sub).trans (price c _ _ hr le_rfl)) k))

theorem movingTrips_antitone {n b s:ℕ}{V:Set Site}(h:b≤s):movingTrips n V s⊆movingTrips n V b:=by
  rintro ω ⟨p,t,a,u,cyc,rg,dis,near,far⟩
  exact ⟨p,t,a,u,cyc,rg,dis,near,fun i=>h.trans_lt (far i)⟩

theorem original_loop_oscillation_tail (L:ℕ)(d:ℝ)(pd:0<d):
    ∃ H N:ℕ, 0<H ∧ ∀ n≥N, ∀ k:ℕ,
      (siteLaw critical).real (movingTrips (H*(6*k)+1) (boxAround 0 (L*n)) ⌊d*n⌋₊)
        ≤ (H:ℝ)*(1/2:ℝ)^k:=by
  obtain ⟨K,hK,half⟩:=single_loop_half
  obtain ⟨M,gt⟩:=exists_nat_gt (((K:ℝ)+1)/d)
  have mp:0<M:=by
    have H:(0:ℝ)<M:=lt_trans (by positivity) gt
    exact_mod_cast H
  have scale:((K:ℝ)+1)≤d*M:=by
    simpa only [mul_comm d (M:ℝ)] using ((div_lt_iff₀ pd).mp gt).le
  let H:ℕ:=(2*(2*L*M+1)+1)^2
  refine ⟨H,20*M,by dsimp [H];positivity,?_⟩
  intro n late k
  let s:=n/M
  have hr:20≤s:=(Nat.le_div_iff_mul_le mp).2 late
  have sp:0<s:=by omega
  have fit:M*s≤n:=by simpa only [s,Nat.mul_comm] using Nat.div_mul_le_self n M
  have upper:n≤2*M*s:=by
    have N:=Nat.mod_add_div' n M
    have p:=Nat.mod_lt n mp
    have non:M≤M*s:=Nat.le_mul_of_pos_right _ sp
    dsimp [s] at *
    nlinarith only [N,p,non]
  have gr:L*n/s≤2*L*M:=by
    have good:L*n≤(2*L*M)*s:=by
      calc _ ≤ L*(2*M*s):=Nat.mul_le_mul_left L upper
           _ = _ := by ring
    have trick:=Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self (2*L*M)) sp
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul sp).2 (good.trans_lt trick))
  let C:=((finite_boxAround 0 (L*n/s+1)).toFinset).image (shortcutGridCenter s)
  have cover(i:Site)(m:i∈boxAround 0 (L*n)):∃c∈C,i∈boxAround c s:=by
    refine ⟨_,Finset.mem_image.mpr ⟨shortcutGridIndex s i,?_,rfl⟩,shortcutGridCenter_close sp i⟩
    exact (finite_boxAround 0 _).mem_toFinset.mpr (shortcutGridIndex_mem_box sp m)
  have card:C.card≤H:=by
    apply Finset.card_image_le.trans
    change (finite_boxAround 0 _).toFinset.card≤_
    rw [←Set.ncard_eq_toFinset_card _ (finite_boxAround 0 _),ncard_boxAround]
    dsimp [H];gcongr
  have phys:K*s+s≤⌊d*n⌋₊:=by
    apply Nat.le_floor
    push_cast
    calc (K:ℝ)*s+s = ((K:ℝ)+1)*s := by ring
         _ ≤ (d*M)*s := mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg _)
         _ ≤ d*n := by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (by exact_mod_cast fit) pd.le
  have many:C.card*(6*k)<H*(6*k)+1:=(Nat.mul_le_mul_right (6*k) card).trans_lt (Nat.lt_succ_self _)
  have sub:=(movingTrips_antitone (n:=H*(6*k)+1) (V:=boxAround 0 (L*n)) phys).trans (movingTrips_net C cover many)
  calc _ ≤ (siteLaw critical).real (⋃c∈C,oneLoopTrips (6*k) c s (K*s)) :=measureReal_mono sub (measure_ne_top _ _)
       _ ≤ ∑c∈C,(siteLaw critical).real (oneLoopTrips (6*k) c s (K*s)) :=measureReal_biUnion_finset_le _ _
       _ ≤ ∑_c∈C,(1/2:ℝ)^k := Finset.sum_le_sum (fun c _=>half c s k hr)
       _ ≤ _ :=by simp only [Finset.sum_const,nsmul_eq_mul];gcongr

#print axioms original_loop_oscillation_tail
end KiwiLean.R404.Triangular.GPSPlane.CCKInterface
end
