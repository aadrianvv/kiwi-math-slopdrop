import KiwiLean.R404.FillCountCost
import KiwiLean.R404.AmplitudePainted

/-! # A comparison criterion with ordinary spanning components

Outside the short conditioning annuli the measured events consist
just of padded crossings through painted squares and counts of
connected components between pairs of square rims. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical

open KiwiLean.R398.Arm.Transform.Stop.Peel Fill Bridge
open PivotalAngle.Amplitude

def CountTests (e : ℝ) : Prop :=
  ∀ S : Finset Index, ∃ᶠ γ in 𝓝[>] (0:ℝ), ∀ (B : Finset Site) (k : ℕ),
    ∀ t u : ℚ, 0 < t → t < u → u < 1 → ∀ᵐ y : Tuple k, Function.Injective y →
      ∃ ρ : ℝ, 0 < ρ ∧ 4*ρ ≤ e ∧ (Pairwise fun a b => 7*ρ < γ*dist (y a) (y b)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ᶠ η in 𝓝[>] (0:ℝ),
          ∀ᶠ p : ℕ × ℕ in atTop,
            counted e γ ρ δ η S B y t p.1 ≤ counted e γ ρ δ η S B y u p.2 + ε

theorem conditional_of_count {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (charts : DomainCharts) {e : ℝ} (ep : 0 < e) (input : CountTests e) :
    ConditionalTests e := by
  intro S
  refine ((input S).and_eventually self_mem_nhdsWithin).mono fun γ g B k t u tp tu u1 => ?_
  have gp : 0 < γ := g.2
  obtain ⟨v,tv,vu⟩ := exists_between tu
  obtain ⟨w,vw,wu⟩ := exists_between vu
  filter_upwards [g.1 B k v w (tp.trans tv) vw (wu.trans u1),clean_ae k γ ep,interior_ae k]
    with y test free inside
  intro inj
  obtain ⟨ρ,pos,small,dist,ok⟩ := test inj
  refine ⟨ρ,pos,small,dist,tendsto_order.mpr
    ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le (le_max_right ..),?_⟩⟩
  intro ε hp
  have cp : 0 < ε/8 := by positivity
  have first := plate_cost dp order gp pos small dist inside free S
    (p:=t) (q:=v) (by exact_mod_cast tp) (by exact_mod_cast tv) (by exact_mod_cast vu.trans u1) cp
  have last := plate_cost dp order gp pos small dist inside free S
    (p:=w) (q:=u) (by exact_mod_cast (tp.trans tv).trans vw) (by exact_mod_cast wu)
      (by exact_mod_cast u1) cp
  have l := count_approx dp order charts gp pos small dist inside free S v cp
  have h := count_approx dp order charts gp pos small dist inside free S w cp
  obtain ⟨δ,pair,f,b,lo,hi,del,tiny⟩ := ((ok _ cp).and_eventually
    (first.and (last.and (l.and (h.and (Eventually.and self_mem_nhdsWithin
      ((eventually_lt_nhds pos).filter_mono nhdsWithin_le_nhds))))))).exists
  obtain ⟨η,across,left,right,mix⟩ := (pair.and_eventually (lo.and (hi.and
    (readout_approx (e:=e) dp order charts gp pos (show 0 < δ from del) tiny dist cp)))).exists
  filter_upwards [across,left_mesh.eventually f,right_mesh.eventually b,
    left_mesh.eventually mix,right_mesh.eventually mix,
    left_mesh.eventually left,right_mesh.eventually right] with p ac fl lr a b l r
  apply max_lt _ hp
  linarith only [hp,ac,(fl B).1,(lr B).2,(abs_le.mp (a S B v)).2,(abs_le.mp (b S B w)).1,
    (abs_le.mp (l B)).2,(abs_le.mp (r B)).1]

theorem snapshot_of_component_tests (charts : DomainCharts) {ρ : ℝ} (pos : 0 < ρ)
    (small : ρ ≤ 1/10000) (angular : Stable (experiment switched ρ))
    (input : ∃ᶠ e in 𝓝[>] (0:ℝ), CountTests e) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) := by
  obtain ⟨c,cp,sharp⟩ := square_rep.sharp charts pos small angular
  exact snapshot_of_conditional cp sharp ((input.and_eventually self_mem_nhdsWithin).mono fun _ h =>
    conditional_of_count cp sharp.powerOrder charts h.2 h.1)

#print axioms snapshot_of_component_tests
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
