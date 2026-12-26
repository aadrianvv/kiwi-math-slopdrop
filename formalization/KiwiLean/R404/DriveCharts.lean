import KiwiLean.R404.DriveSelect
import KiwiLean.R404.DriveActual

/-! Large physical domains admit plans in which every reported tip lift
is exactly the sum of principal angular displacements of the pointed
chart through a chain of legal single-tile transitions. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

structure ChartPlan (U : Set Site) (ε K A M b : ℝ) extends Plan U ε K A M b where
  charts : ∀ i, Pointed (view i).sites
  domains : ∀ i, Domain (view i).sites
  arc : ∀ i, (charts i).WhiteArc (view i).white (view i).state.angle
  route : ∀ i ω, Route view charts (mesh ε) i ((rule i).dest ω) (motion (rule i) ω)

theorem chart_plan {U : Set Site} {ε A β L p : ℝ} (P : Physical U A β L)
    (ap : 0 < A) (S : Scale ε (radius U) A β L) (diam : P.TileMesh)
    (tests : P.CardyEstimate) (rings : P.RingEstimate p)
    (pos : 0 < p) (pg : p < 1) (tiny : ε ≤ 1/100)
    (layer : Layer ε 36 3072) (small : 1*mesh ε^3 ≤ 1/2) :
    Nonempty (ChartPlan U ε 36 3072 (ringBudget p) (ringExponent p)) := by
  let B := (P.atlas ap S diam tests rings).arena S.fine.tiny
  choose rule link using decide_route B P.maps (mapped P ap S diam tests rings)
    S.fine pos pg tiny layer le_rfl (by norm_num) small
  exact ⟨⟨⟨P.pos,P.view,P.first,P.sites,P.exterior,P.starts,P.sound,rule⟩,
    P.maps,P.domains,P.arc,link⟩⟩

theorem chart_power :
    ∃ q p R : ℝ, 0 < q ∧ 0 < p ∧ p < 1 ∧ ∀ U : Set Site, Domain U → R ≤ radius U →
      Nonempty (ChartPlan U (radius U ^ (-q)) 36 3072 (ringBudget p) (ringExponent p)) := by
  obtain ⟨A,β,L,p,R,ap,bp,pp,lt,build⟩ :=
    (conformal_of_local TileDomain.Mapping.domain_charts markedCardy ringGap).physical
  have qp : 0 < β/120 := by positivity
  obtain ⟨N,hn⟩ := eventually_atTop.mp ((scale_eventually ap bp L).and
    ((layer_eventually qp (le_refl 36) zero_le_one (le_refl 3072)).and
      ((tendsto_rpow_neg_atTop qp).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/100)))))
  refine ⟨β/120,p,max R N,qp,pp,lt,?_⟩
  intro U dom big
  obtain ⟨r,n⟩ := max_le_iff.mp big
  obtain ⟨P,diam,tests,rings⟩ := build U dom r
  obtain ⟨s,⟨layer,small⟩,tiny⟩ := hn _ n
  exact chart_plan P ap s diam tests rings pp lt tiny.le layer small

#print axioms chart_power

end
end KiwiLean.R404.Triangular.Drive
