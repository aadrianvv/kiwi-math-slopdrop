import KiwiLean.R404.DriveAdaptive
import KiwiLean.R398.HalfRingComplete
import KiwiLean.R398.KSMarkedCardy
import KiwiLean.R404.TileCharts

/-! Unconditional estimate for true lattice exploration plans
in every sufficiently large hole-free domain. The compensation
uses variance six per unit of conformal time. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "μ" => siteLaw critical

theorem plans : PlanPower :=
  (conformal_of_local TileDomain.Mapping.domain_charts markedCardy ringGap).physical.atlas.arena.engine.plan

theorem actual : ∃ q b K A M : ℝ, 0 < q ∧ 0 < b ∧ 0 ≤ A ∧ 6 ≤ M ∧
    ∀ L : ℝ, 0 ≤ L → ∃ B R : ℝ, 0 ≤ B ∧
      ∀ U : Set Site, Domain U → R ≤ radius U →
        ∃ P : Plan U (radius U ^ (-q)) K A M b,
        ∀ T : ℝ, ∀ f : ℕ → P.pos → ℝ, (∀ k i, |f k i| ≤ L) →
          ‖(∫ ω, run P T f U.ncard P.first ω ∂μ) - 1‖ ≤
            B * mesh (radius U ^ (-q)) * reserve L T 0 := by
  obtain ⟨q,b,A,M,K,qp,bp,ap,mp,ok⟩ := plans
  obtain ⟨R,build⟩ := ok K le_rfl
  refine ⟨q,b,K,A,M,qp,bp,ap,mp,?_⟩
  intro L lp
  obtain ⟨C,t,tp,test⟩ := uniform_control lp ap
  obtain ⟨N,high⟩ := eventually_atTop.mp (fine_mesh qp tp)
  refine ⟨charge L C,max 1 (max N R),?_,?_⟩
  · obtain ⟨x,pos,tiny⟩ := ((eventually_gt_atTop (0:ℝ)).and (fine_mesh qp tp)).exists
    exact charge_nn lp (test _ (by positivity : 0 < x^(-q)) tiny).cp
  intro U dom big
  obtain ⟨one,x⟩ := max_le_iff.mp big
  obtain ⟨n,r⟩ := max_le_iff.mp x
  obtain ⟨P⟩ := build U dom r
  have p := zero_lt_one.trans_le one
  exact ⟨P,fun T f sm => start P T f (test _ (by positivity) (high _ n)) sm⟩

#print axioms actual

end
end KiwiLean.R404.Triangular.Drive
