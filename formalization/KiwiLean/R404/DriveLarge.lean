import KiwiLean.R404.DriveEnvelope
import KiwiLean.R404.DriveCharts

/-! On all sufficiently large lattice domains choose charted
explorations with simultaneous drift, mesh cost and occupation
bounds. The threshold K is allowed to exceed the minimum value 36. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

theorem controlled_charts :
    ∃ q p K C R : ℝ, 0 < q ∧ 0 < p ∧ p < 1 ∧ 3072 ≤ K ∧ 0 < C ∧
      ∀ U : Set Site, Domain U → R ≤ radius U →
        ∃ P : ChartPlan U (radius U ^ (-q)) K 3072 (ringBudget p) (ringExponent p),
          Controlled P.toPlan.trace (radius U ^ (-q)) (ringExponent p) C := by
  obtain ⟨A,β,L,p,R,ap,bp,pp,lt,build⟩ :=
    (conformal_of_local TileDomain.Mapping.domain_charts markedCardy ringGap).physical
  have qp : 0 < β/120 := by positivity
  obtain ⟨K,C,H,kp,ak,cp,ctl⟩ := envelope_exists (b:=ringExponent p)
    (by norm_num : (0:ℝ) ≤ 3072) (show 6 ≤ ringBudget p from le_max_left _ _) qp
  obtain ⟨N,hn⟩ := eventually_atTop.mp ((scale_eventually ap bp L).and
    ((layer_eventually qp kp zero_le_one (le_refl 3072)).and
      ((tendsto_rpow_neg_atTop qp).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/100)))))
  refine ⟨β/120,p,K,C,max H (max R N),qp,pp,lt,ak,cp,?_⟩
  intro U dom big
  obtain ⟨h,big⟩ := max_le_iff.mp big
  obtain ⟨r,n⟩ := max_le_iff.mp big
  obtain ⟨P,diam,tests,rings⟩ := build U dom r
  obtain ⟨s,⟨layer,small⟩,tiny⟩ := hn _ n
  let B := (P.atlas ap s diam tests rings).arena s.fine.tiny
  choose rule link using decide_route B P.maps (mapped P ap s diam tests rings)
    s.fine pp lt tiny.le layer le_rfl (by norm_num) small
  exact ⟨⟨⟨P.pos,P.view,P.first,P.sites,P.exterior,P.starts,P.sound,rule⟩,
    P.maps,P.domains,P.arc,link⟩,ctl U dom h _⟩

#print axioms controlled_charts

end
end KiwiLean.R404.Triangular.Drive
