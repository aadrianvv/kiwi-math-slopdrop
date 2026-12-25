import KiwiLean.R404.RingRoughInteriorRead
import KiwiLean.R404.RingEightTipPrice

/-! # Uniform interior determination of a genuine rough-board crossing

The aperture and the retained compact chart disk are chosen before the
board. For each separated set of marks a single high probability event
works for every deep repainting and every intermediate discretization. -/

noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Filter MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular
open scoped Topology

theorem critical_interior_read {g ε δ : ℝ} (gp : 0 < g) (ep : 0 < ε) (dp : 0 < δ) :
    ∃ d w M : ℝ, 0 < d ∧ 8*d ≤ w ∧ w ≤ δ ∧
      ∀ {V : Set Site}, Domain V → M ≤ radius V → ∀ (D : Pointed V) (z : Triple),
        g ≤ z 0 → g ≤ z 1-z 0 → g ≤ z 2-z 1 → g ≤ 2*π-z 2 →
        (siteLaw critical).real {ω | ¬ D.interiorRead z d w ω} < ε := by
  let out := min (g/64) (1/100)
  have op : 0 < out := lt_min (by positivity) (by norm_num)
  have os : out ≤ 1/100 := min_le_right ..
  have wide : 8*out ≤ g/8 := by linarith only [show out ≤ g/64 from min_le_left ..]
  let η := ε/3
  have pos : 0 < η := by unfold η; positivity
  obtain ⟨a,A,ap,arms⟩ := small_tip_arms ringGap op os (show 0 < (η/2)/8 by positivity)
  let cut := min a out
  have cp : 0 < cut := lt_min ap op
  have co : cut ≤ out := min_le_right ..
  obtain ⟨u,B,up,attach⟩ := critical_rough_attachment (show 0 < cut/8 by positivity) pos
  let b := min (min (cut/16) (u/8)) (δ/4)
  have bp : 0 < b := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have bc : 16*b ≤ cut := by
    linarith only [show b ≤ cut/16 from (min_le_left ..).trans (min_le_left ..)]
  have bu : 8*b ≤ u := by
    linarith only [show b ≤ u/8 from (min_le_left ..).trans (min_le_right ..)]
  have bd : 4*b ≤ δ := by linarith only [show b ≤ δ/4 from min_le_right ..]
  obtain ⟨h,C,hp,hb,fork⟩ := critical_fork_escape bp (by linarith only [bc,co,os]) op pos
  have vanish : Tendsto (fun r : ℝ => 4*(tileConstant*r^(-holder))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_rpow_neg_atTop holder_pos).const_mul tileConstant).const_mul (4:ℝ)
  obtain ⟨L,mesh⟩ := eventually_atTop.mp (vanish.eventually_lt_const hp)
  refine ⟨h/2,4*b,max (max A B) (max C L),half_pos hp,by linarith only [hb],bd,?_⟩
  intro V dom vm D z f m t l
  obtain ⟨⟨ma,mb⟩,mc,ml⟩ := by simpa only [max_le_iff] using vm
  let μ := siteLaw critical
  let E := D.dualTipBad z cut out
  let F := D.forkEscape h b out
  let G := {ω | ¬(D.localAttachment u (cut/8) ω ∧ D.localAttachment u (cut/8) (flipColors ω))}
  have cost (s : ℝ) : μ.real (arm V (D.tipDist s) cut out) < (η/2)/8 := by
    refine lt_of_le_of_lt (measureReal_mono ?_ (measure_ne_top _ _)) (arms dom ma D s)
    rintro ω ⟨x,y,hx,hy,path⟩
    exact ⟨x,y,hx.trans (min_le_left ..),hy,path⟩
  have price : μ.real E < η := eight_tip_price dom.1
    (fun i => D.tipDist (ends4 0 (z 0) (z 1) (z 2) i))
    (fun i => D.tipDist (ends4 (z 0) (z 1) (z 2) (2*π) i))
    pos (fun _ => cost _) (fun _ => cost _)
  have small {ω : Config} (ok : D.localAttachment u (cut/8) ω) :
      D.localAttachment (8*b) (cut/8) ω :=
    fun s x y near => ok s x y (near.trans bu)
  have cover : {ω | ¬ D.interiorRead z (h/2) (4*b) ω} ⊆ E ∪ (F ∪ G) := by
    intro ω bad
    by_contra off
    have both : ω ∉ G := fun hG => off (Or.inr (Or.inr hG))
    obtain ⟨one,two⟩ := of_not_not both
    exact bad (D.read_after_deletion z gp f m t l cp co os wide hp hb bc
      (mesh _ ml).le (fun q => off (Or.inr (Or.inl q))) (fun q => off (Or.inl q))
      (small one) (small two))
  have side : μ.real (F ∪ G) < η + η :=
    (measureReal_union_le ..).trans_lt (add_lt_add (fork dom mc D) (attach dom mb D))
  exact (measureReal_mono cover (measure_ne_top μ _)).trans_lt
    ((measureReal_union_le ..).trans_lt ((add_lt_add price side).trans_eq
      (show η+(η+η) = ε by unfold η; ring)))

#print axioms critical_interior_read
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
