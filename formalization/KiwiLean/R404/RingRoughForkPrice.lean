import KiwiLean.R404.RingRoughForkGrid

/-! Simultaneous critical estimate for all chains of deleted bright
two-arm sites. No bound on their multiplicity or spacing is assumed. -/

noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Filter MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular KiwiLean.R404.RingTransfer
open scoped Topology

theorem critical_fork_escape {b L ε : ℝ} (bp : 0 < b) (bs : b ≤ 1/50)
    (lp : 0 < L) (ep : 0 < ε) :
    ∃ h M : ℝ, 0 < h ∧ h ≤ b ∧ ∀ {V : Set Site}, Domain V → M ≤ radius V → ∀ D : Pointed V,
      (siteLaw critical).real (D.forkEscape h b L) < ε := by
  classical
  obtain ⟨T,U,unit,split,grid⟩ := rim_sentinel_grid lp
  let c := (U.card:ℝ)
  let η := (ε/2)/(c+1)
  have cp : 0 < c+1 := by unfold c; positivity
  have pos : 0 < η := div_pos (half_pos ep) cp
  obtain ⟨a,A,ap,arms⟩ := small_tip_arms ringGap (half_pos bp) (by linarith only [bs]) pos
  let k := min a b / 2
  have kp : 0 < k := half_pos (lt_min ap bp)
  have cap : 2*k ≤ min a b := by unfold k; linarith
  obtain ⟨δ,δp,near⟩ := grid (k/2) (half_pos kp)
  let d := min δ (k/2)
  have dp : 0 < d := lt_min δp (half_pos kp)
  have dδ : d ≤ δ := min_le_left ..
  have dk : 2*d ≤ k := by linarith only [show d ≤ k/2 from min_le_right ..]
  obtain ⟨r,R,rp,triples⟩ := critical_rough_three_arms dp (half_pos ep)
  let h := min d (r/2)
  have hp : 0 < h := lt_min dp (half_pos rp)
  have hd : h ≤ d := min_le_left ..
  have hr : h ≤ r/2 := min_le_right ..
  have kb := cap.trans (min_le_right ..)
  have vanish : Tendsto (fun u : ℝ => 2*(tileConstant*u^(-holder))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_rpow_neg_atTop holder_pos).const_mul tileConstant).const_mul (2:ℝ)
  obtain ⟨M,mesh⟩ := eventually_atTop.mp (vanish.eventually_lt_const hp)
  refine ⟨h,max (max A R) M,hp,by linarith only [hd,dk,kb,kp],?_⟩
  intro V dom vm D
  obtain ⟨⟨ma,mr⟩,mm⟩ := by simpa only [max_le_iff] using vm
  have fine := mesh (radius V) mm
  have cover := D.fork_escape_at_grid T U unit split near dp hd dδ dk kb
    (hr.trans (half_le_self rp.le)) (by linarith only [hr,fine]) (fine.le.trans (hd.trans dδ))
  let μ := siteLaw critical
  let E := fun u : U => arm V (D.tipDist u.val.arg) (2*k) (b/2)
  have one (u : U) : μ.real (E u) ≤ η := by
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (arms dom ma D u.val.arg).le
    rintro ω ⟨x,y,hx,hy,path⟩
    exact ⟨x,y,hx.trans (cap.trans (min_le_left ..)),hy,path⟩
  have total : μ.real (⋃ u, E u) ≤ ε/2 := by
    calc
      _ ≤ ∑ u, μ.real (E u) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _u : U, η := Finset.sum_le_sum (fun u _ => one u)
      _ = c*η := by simp [c]
      _ ≤ (c+1)*η := mul_le_mul_of_nonneg_right (by linarith) pos.le
      _ = ε/2 := mul_div_cancel₀ _ cp.ne'
  exact (measureReal_mono cover (measure_ne_top μ _)).trans_lt
    ((measureReal_union_le ..).trans_lt ((add_lt_add_of_lt_of_le (triples dom mr D) total).trans_eq
      (add_halves ε)))

#print axioms critical_fork_escape
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
