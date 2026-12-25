import KiwiLean.R404.RingRoughChartSpace

/-! Compact convergence and convergence of the marked directions give
strict physical inclusion of the entire retained disk and both ports. -/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle.Amplitude
open Set Filter MeasureTheory Metric Real KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Cardy KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R398.Arm.Transform.Stop.Peel.Boundary

theorem port_room {V U : Set Site} (D : Pointed V) (E : Pointed U) {d w : ℝ} (dp : 0 < d)
    (dw : 8*d ≤ w) {x y : Site} (centerNear : dist (E.project (center y)) (D.project (center x)) ≤ d/8)
    (axis : dist D.d E.d ≤ d) {a b c u : ℝ} (ac : |a-c| ≤ d) (bu : |b-u| ≤ d) (cu : c ≤ u)
    (mem : x ∈ D.arcTube a b w) : y ∈ E.arcTube c u (2*w) := by
  obtain ⟨t,⟨at',tb⟩,close⟩ := mem
  let s := max c (min u t)
  have st : |t-s| ≤ d := by
    unfold s
    rw [abs_le]
    obtain ⟨l,r⟩ := abs_le.mp ac
    obtain ⟨p,q⟩ := abs_le.mp bu
    rcases le_total u t with ut | tu
    · rw [min_eq_left ut,max_eq_right cu]
      constructor <;> linarith
    rw [min_eq_right tu]
    rcases le_total c t with ct | tc
    · rw [max_eq_right ct]
      constructor <;> linarith
    rw [max_eq_left tc]
    constructor <;> linarith
  refine ⟨s,⟨le_max_left ..,max_le cu (min_le_left ..)⟩,?_⟩
  have move : dist (D.d*direction t) (E.d*direction s) ≤ 2*d := by
    refine (dist_triangle _ (D.d*direction s) _).trans ?_
    rw [dist_eq_norm,dist_eq_norm,← mul_sub,← sub_mul,norm_mul,norm_mul,D.unit,Boundary.unit,
      one_mul,mul_one,← dist_eq_norm,← dist_eq_norm]
    linarith only [axis,(Boundary.upper t s).trans st]
  unfold Pointed.tipDist at close ⊢
  rw [← D.relative_edge t,D.relative_dist,D.edge_project] at close
  rw [← E.relative_edge s,E.relative_dist,E.edge_project]
  refine (dist_triangle _ (D.project (center x)) _).trans ?_
  linarith only [centerNear,close,move,dw,dp,
    dist_triangle (D.project (center x)) (D.d*direction t) (E.d*direction s)]

theorem chart_panel_room {V U : Set Site} (D : Pointed V) (E : Pointed U)
    {d w N M : ℝ} (dp : 0 < d) (dw : 8*d ≤ w) (mp : 0 < M) (size : M ≤ radius U)
    (near : ∀ z : ℂ, ‖z‖ ≤ 1-d → dist (D.map z/(N:ℂ)) (E.map z/(M:ℂ)) ≤ panelMargin d)
    (axis : dist D.d E.d ≤ d) {z t : Triple} (angles : ‖z-t‖ ≤ d) (tag : Tagged E t) :
    panelRoom (panelMargin d) N M (chartPanel D z d w) (chartPanel E t (d/2) (2*w)) := by
  intro i x hx y close
  have base : x ∈ V ∩ {y | ‖D.relative (center y)‖ < 1-d} := by
    fin_cases i
    · exact hx
    · exact hx.1
    exact hx.1
  have sm : ‖D.project (center x)‖ < 1-d := by
    simpa only [mem_ofPred_eq,Pointed.relative,norm_mul,norm_inv,D.unit,inv_one,one_mul] using base.2
  have move := near _ sm.le
  rw [D.right (subset_closure (Banks.center_in base.1))] at move
  have nearY := (dist_triangle (center y/(M:ℂ)) _ _).trans_lt (add_lt_add_of_lt_of_le close move)
  rw [← two_mul] at nearY
  obtain ⟨vy,loc⟩ := panel_inverse E.toDiskMap dp mp size sm.le nearY
  have core : y ∈ U ∩ {v | ‖E.relative (center v)‖ < 1-d/2} := by
    refine ⟨vy,?_⟩
    rw [mem_ofPred_eq,Pointed.relative,norm_mul,norm_inv,E.unit,inv_one,one_mul]
    rw [dist_eq_norm] at loc
    linarith only [sm,dp,(abs_le.mp ((abs_norm_sub_norm_le _ _).trans loc)).2]
  have err (j : Fin 3) : |z j-t j| ≤ d := (norm_le_pi_norm (z-t) j).trans angles
  fin_cases i
  · exact core
  · exact ⟨core,port_room D E dp dw loc axis (by rw [sub_self,abs_zero]; exact dp.le)
      (err 0) (tag.range 0).1.le hx.2⟩
  exact ⟨core,port_room D E dp dw loc axis (err 1) (err 2) tag.next.le hx.2⟩

#print axioms chart_panel_room
end KiwiLean.R404.Triangular.PivotalAngle.Amplitude
