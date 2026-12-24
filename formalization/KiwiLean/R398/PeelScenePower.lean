import KiwiLean.R398.PeelScene

/-!
# Reduction to three independent local statements

The chart input is qualitative and concerns only actual finite
hole-free domains. The crossing test is for literal four-vertex
quadrilaterals, and the half-ring bound for literal walks in one
layer. No scene, reveal rule, angular order, coupling or driving
estimate occurs in the hypotheses.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter Metric Real Cardy Boundary
open scoped Topology
noncomputable section

def MarkedCardy : Prop :=
  ∃ A β L : ℝ, 0 < A ∧ 0 < β ∧
    ∀ (V : Set Site) (dom : Domain V) (D : Pointed V), Corner (D.edge 0) →
      L ≤ radius V → ∀ a : Triple, Tagged D a →
      (‖a-Cardy.regular‖ ≤ 1/8 ∨ ‖a-skew‖ ≤ 1/8) →
      |(D.quad dom a).prob - Phi a| ≤ localError A β V

def RingGap : Prop :=
  ∃ A β L p : ℝ, 0 < A ∧ 0 < β ∧ 0 < p ∧ p < 1 ∧
    ∀ (V : Set Site), Domain V → ∀ D : Pointed V, L ≤ radius V →
      Blocked V D.coord (localError A β V) (1/100) p

theorem small_error {A β : ℝ} (bp : 0 < β) (L : ℝ) :
    ∃ B : ℝ, L ≤ B ∧ ∀ m : ℝ, B ≤ m → Small (A*m^(-β)) (1/100) := by
  have limit : Tendsto (fun m : ℝ => A*m^(-β)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop bp).const_mul A
  obtain ⟨B,h⟩ := eventually_atTop.1
    (limit.eventually (gt_mem_nhds (show (0:ℝ) < (1/100)^3/64 by norm_num)))
  exact ⟨max L B,le_max_left _ _,fun m hm =>
    ⟨by norm_num,le_rfl,(h m ((max_le_iff.mp hm).2)).le⟩⟩

namespace Scene

variable {U : Set Site} {A β L : ℝ}

theorem chart_mesh (J : Scene U) (le : tileConstant ≤ A) (weak : β ≤ holder)
    (one : 1 ≤ radius J.sites) : J.chart.Mesh (localError A β J.sites) :=
  fun x hx z hz w hw => (J.chart.toDiskMap.power_mesh x hx z hz w hw).trans
    (error_mono one tileConstant_pos le weak)

def physical (charts : DomainCharts)
    (le : tileConstant ≤ A) (weak : β ≤ holder) (top : 1 ≤ L)
    (small : ∀ m : ℝ, L ≤ m → Small (A*m^(-β)) (1/100))
    (J : Scene U) (sites : J.view.sites = U) (exterior : J.view.white = Uᶜ)
    (starts : J.view.state = initial) : Physical U A β L where
  pos := Scene U
  view := view
  maps := chart
  first := J
  sites := sites
  exterior := exterior
  starts := starts
  sound := sound
  domains K := K.dom
  arc K := K.paint.arc
  marked := marked
  marks K _ _ := K.marks
  select K large _ := K.select (K.chart_mesh le weak (top.trans large))
    (mul_pos (tileConstant_pos.trans_le le) (rpow_pos_of_pos K.chart.toDiskMap.pos _))
    ((small _ large).le.trans (small _ large).tiny)
  reveal K _ _ marked near large gap := by
    change 32*localError A β K.sites ≤ 2*π-(2*π-K.width) at gap
    rw [sub_sub_cancel] at gap
    exact K.reveal charts (K.chart_mesh le weak (top.trans large))
      (mul_pos (tileConstant_pos.trans_le le) (rpow_pos_of_pos K.chart.toDiskMap.pos _))
      (small _ large) gap marked near

end Scene

theorem conformal_of_local (charts : DomainCharts) (tests : MarkedCardy)
    (rings : RingGap) : ConformalPower := by
  obtain ⟨A,β,L,ap,bp,test⟩ := tests
  obtain ⟨B,γ,M,p,bpos,gp,pp,lt,ring⟩ := rings
  let C := max (max A B) tileConstant
  let η := min (min β γ) holder
  have ep : 0 < η := lt_min (lt_min bp gp) holder_pos
  obtain ⟨N,high,small⟩ := small_error (A := C) ep (max (max L M) 1)
  have one := (le_max_right (max L M) 1).trans high
  have both := (le_max_left (max L M) 1).trans high
  have ac : A ≤ C := (le_max_left A B).trans (le_max_left _ _)
  have bc : B ≤ C := (le_max_right A B).trans (le_max_left _ _)
  have eb : η ≤ β := (min_le_left _ _).trans (min_le_left _ _)
  have eg : η ≤ γ := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨C,η,N,p,0,ap.trans_le ac,ep,pp,lt,?_⟩
  intro U dom _
  obtain ⟨J,sites,exterior,starts⟩ := Scene.first charts dom
  refine ⟨Scene.physical charts (le_max_right _ _) (min_le_right _ _) one small
    J sites exterior starts,?_,?_⟩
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

theorem transform_of_local (charts : DomainCharts) (tests : MarkedCardy) (rings : RingGap) :
    ∃ c : ℝ, 0 < c ∧ TransformPower c :=
  (conformal_of_local charts tests rings).transform_power

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
