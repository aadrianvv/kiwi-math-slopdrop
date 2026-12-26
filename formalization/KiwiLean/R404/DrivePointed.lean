import KiwiLean.R404.DriveLarge

/-! Prescribing the initial chart and any corner as the starting
point of the physical exploration. The local estimates apply uniformly
to all such initial scenes, with unchanged constants. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Boundary
theorem corner_charts :
    ∃ A β L p : ℝ, 0 < A ∧ 0 < β ∧ 0 < p ∧ p < 1 ∧
      ∀ U : Set Site, Domain U → ∀ D : Pointed U, Corner (D.edge 0) →
        ∃ P : Physical U A β L, P.TileMesh ∧ P.CardyEstimate ∧ P.RingEstimate p ∧
          (P.maps P.first).relative = D.relative := by
  obtain ⟨A,β,L,ap,bp,test⟩ := markedCardy
  obtain ⟨B,γ,M,p,bpos,gp,pp,lt,ring⟩ := ringGap
  let C := max (max A B) tileConstant
  let η := min (min β γ) holder
  have ep : 0 < η := lt_min (lt_min bp gp) holder_pos
  obtain ⟨N,high,small⟩ := Peel.small_error (A := C) ep (max (max L M) 1)
  have one := (le_max_right (max L M) 1).trans high
  have both := (le_max_left (max L M) 1).trans high
  have ac : A ≤ C := (le_max_left A B).trans (le_max_left _ _)
  have bc : B ≤ C := (le_max_right A B).trans (le_max_left _ _)
  have eb : η ≤ β := (min_le_left _ _).trans (min_le_left _ _)
  have eg : η ≤ γ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨C,η,N,p,ap.trans_le ac,ep,pp,lt,?_⟩
  intro U dom D tip
  let J : Scene U := ⟨U,Uᶜ,2*π,dom.1,Subset.rfl,dom,D,Painting.initial _ tip⟩
  have starts : J.view.state = initial := by simp [J,Scene.view,initial]
  refine ⟨Scene.physical TileDomain.Mapping.domain_charts (le_max_right _ _) (min_le_right _ _) one small
    J rfl rfl starts,?_,?_,?_,rfl⟩
  · intro K large
    change Scene U at K
    exact K.chart_mesh (le_max_right _ _) (min_le_right _ _) (one.trans large)
  · intro K Q R marked near large
    change Scene U at K
    change K.marked Q R at marked
    change N ≤ radius K.sites at large
    obtain ⟨a,b,t,u,rfl,rfl⟩ := marked
    have est := test K.sites K.dom K.chart K.paint.tip (((max_le_iff.mp both).1).trans large)
    have cmp := error_mono (one.trans large) ap ac eb
    exact ⟨(est a t (Or.inl near.reg)).trans cmp,(est b u (Or.inr near.sk)).trans cmp⟩
  · intro K large r low high
    change Scene U at K
    change N ≤ radius K.sites at large
    have cmp := error_mono (one.trans large) bpos bc eg
    exact ring K.sites K.dom K.chart (((max_le_iff.mp both).2).trans large)
      r (cmp.trans low) high

theorem pointed_controlled :
    ∃ q p K C R : ℝ, 0 < q ∧ 0 < p ∧ p < 1 ∧ 3072 ≤ K ∧ 0 < C ∧
      ∀ U : Set Site, Domain U → R ≤ radius U → ∀ D : Pointed U, Corner (D.edge 0) →
        ∃ P : ChartPlan U (radius U ^ (-q)) K 3072 (ringBudget p) (ringExponent p),
          Controlled P.toPlan.trace (radius U ^ (-q)) (ringExponent p) C ∧
          (P.charts P.first).relative = D.relative := by
  obtain ⟨A,β,L,p,ap,bp,pp,lt,build⟩ :=
    corner_charts
  have qp : 0 < β/120 := by positivity
  obtain ⟨K,C,H,kp,ak,cp,ctl⟩ := envelope_exists (b:=ringExponent p)
    (by norm_num : (0:ℝ) ≤ 3072) (show 6 ≤ ringBudget p from le_max_left _ _) qp
  obtain ⟨N,hn⟩ := eventually_atTop.mp ((scale_eventually ap bp L).and
    ((layer_eventually qp kp zero_le_one (le_refl 3072)).and
      ((tendsto_rpow_neg_atTop qp).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/100)))))
  refine ⟨β/120,p,K,C,max H N,qp,pp,lt,ak,cp,?_⟩
  intro U dom big D tip
  obtain ⟨h,n⟩ := max_le_iff.mp big
  obtain ⟨P,diam,tests,rings,eq⟩ := build U dom D tip
  obtain ⟨s,⟨layer,small⟩,tiny⟩ := hn _ n
  let B := (P.atlas ap s diam tests rings).arena s.fine.tiny
  choose rule link using decide_route B P.maps (mapped P ap s diam tests rings)
    s.fine pp lt tiny.le layer le_rfl (by norm_num) small
  exact ⟨⟨⟨P.pos,P.view,P.first,P.sites,P.exterior,P.starts,P.sound,rule⟩,
    P.maps,P.domains,P.arc,link⟩,ctl U dom h _,eq⟩

#print axioms pointed_controlled

end
end KiwiLean.R404.Triangular.Drive
