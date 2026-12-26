import KiwiLean.R404.DriveArcCorner
import KiwiLean.R404.DriveArcPrice
import KiwiLean.R404.DriveArcRules

/-! Construct physical explorations carrying all auxiliary endpoints,
with the original full-plan control estimates and the fresh error bound
at every admissible width. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric
namespace Shadow

structure TrackArc {U : Set Site} {ε K A M b : ℝ} (P : ChartPlan U ε K A M b) (p : ℝ) where
  mark : ∀ i, Mark (P.charts i)
  order : ∀ i, (P.view i).state.angle ≤ (mark i).angle
  carry : ∀ i ω, Carries (mark i) (mark ((P.rule i).dest ω)) ω (mesh ε) (motion (P.rule i) ω)
    (dt (P.view i).state (P.view ((P.rule i).dest ω)).state)
  cost : ∀ i, (P.view i).state.clock < log (radius U)/2 → Priced (mark i) ε p

theorem simultaneous (ι : Type) [Nonempty ι] :
    ∃ q p K C R : ℝ, 0 < q ∧ 0 < p ∧ p < 1 ∧ 3072 ≤ K ∧ 0 < C ∧
      ∀ U : Set Site, Domain U → R ≤ radius U → ∀ D : Pointed U, ∀ M : ι → Mark D,
        ∃ P : ChartPlan U (radius U ^ (-q)) K 3072 (ringBudget p) (ringExponent p),
          Controlled P.toPlan.trace (radius U ^ (-q)) (ringExponent p) C ∧
          (P.charts P.first).relative = D.relative ∧
          ∀ j, ∃ T : TrackArc P p, (T.mark P.first).width = (M j).width ∧
            (T.mark P.first).body = (M j).body := by
  obtain ⟨A,β,L,p,ap,bp,pp,lt,build⟩ :=
    corner_charts ι
  have qp : 0 < β/120 := by positivity
  obtain ⟨K,C,H,kp,ak,cp,ctl⟩ := envelope_exists (b:=ringExponent p)
    (by norm_num : (0:ℝ) ≤ 3072) (show 6 ≤ ringBudget p from le_max_left _ _) qp
  obtain ⟨N,hn⟩ := eventually_atTop.mp ((scale_eventually ap bp L).and
    ((layer_eventually qp kp zero_le_one (le_refl 3072)).and
      ((tendsto_rpow_neg_atTop qp).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/100)))))
  refine ⟨β/120,p,K,C,max H N,qp,pp,lt,ak,cp,?_⟩
  intro U dom big D M
  obtain ⟨h,n⟩ := max_le_iff.mp big
  obtain ⟨P,diam,tests,rings,eq,T,bind,order,seeds⟩ := build U dom D M
  obtain ⟨s,⟨layer,small⟩,tiny⟩ := hn _ n
  let B := (P.atlas ap s diam tests rings).arena s.fine.tiny
  choose rule link using decide_route B P.maps T (mapped P T bind ap s diam tests rings)
    s.fine pp lt tiny.le layer le_rfl (by norm_num) small
  exact ⟨⟨⟨P.pos,P.view,P.first,P.sites,P.exterior,P.starts,P.sound,rule⟩,
    P.maps,P.domains,P.arc,fun i ω => (link i ω).1⟩,
    ctl U dom h _,eq,fun j => ⟨⟨fun i => T i j,fun i => order i j,fun i ω => (link i ω).2 j,
      fun i early => priced P s diam rings pp lt i early (T i j)⟩,seeds j⟩⟩

theorem pointed_controlled :
    ∃ q p K C R : ℝ, 0 < q ∧ 0 < p ∧ p < 1 ∧ 3072 ≤ K ∧ 0 < C ∧
      ∀ U : Set Site, Domain U → R ≤ radius U → ∀ D : Pointed U, ∀ M : Mark D,
        ∃ P : ChartPlan U (radius U ^ (-q)) K 3072 (ringBudget p) (ringExponent p),
          Controlled P.toPlan.trace (radius U ^ (-q)) (ringExponent p) C ∧
          (P.charts P.first).relative = D.relative ∧
          ∃ T : TrackArc P p, (T.mark P.first).width = M.width ∧ (T.mark P.first).body = M.body := by
  obtain ⟨q,p,K,C,R,qp,pp,lt,ak,cp,build⟩ := simultaneous Unit
  refine ⟨q,p,K,C,R,qp,pp,lt,ak,cp,?_⟩
  intro U dom big D M
  obtain ⟨P,ctl,eq,T⟩ := build U dom big D (fun _ => M)
  exact ⟨P,ctl,eq,T ()⟩

#print axioms simultaneous
#print axioms pointed_controlled

end Shadow

end
end KiwiLean.R404.Triangular.Drive
