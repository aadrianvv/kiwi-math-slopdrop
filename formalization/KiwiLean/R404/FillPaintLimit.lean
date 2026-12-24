import KiwiLean.R404.FillPaintCost

/-! # A comparison criterion using painted squares and free annuli -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical

open KiwiLean.R398.Arm.Transform.Stop.Peel Fill Bridge

theorem paint_across {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (charts : DomainCharts)
    {k : ℕ} {e γ ρ : ℝ} (gp : 0 < γ) (pos : 0 < ρ) (small : 4*ρ ≤ e)
    {y : Tuple k} (dist : Pairwise fun a b => 7*ρ < γ*dist (y a) (y b))
    (inside : interior y) (free : clean γ e y)
    {S : Finset Index} {B : Finset Site} {t v w u : ℝ}
    (tp : 0 < t) (tv : t < v) (vw : v < w) (wu : w < u) (u1 : u < 1)
    (cmp : ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ᶠ η in 𝓝[>] (0:ℝ),
      leAcross (readout e γ ρ δ η S B y v) (readout e γ ρ δ η S B y w)) :
    leAcross (conditional e γ ρ S B y t) (conditional e γ ρ S B y u) := by
  apply tendsto_order.mpr
  refine ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le (le_max_right ..),?_⟩
  intro ε ep
  have hp : 0 < ε/5 := by positivity
  have first := plate_cost dp order gp pos small dist inside free S tp tv (vw.trans (wu.trans u1)) hp
  have last := plate_cost dp order gp pos small dist inside free S (tp.trans (tv.trans vw)) wu u1 hp
  obtain ⟨δ,pair,f,l,del,tiny⟩ := (cmp.and_eventually (first.and (last.and
    (Eventually.and self_mem_nhdsWithin ((eventually_lt_nhds pos).filter_mono
      nhdsWithin_le_nhds))))).exists
  obtain ⟨η,across,mix⟩ := (pair.and_eventually (readout_approx (e:=e) dp order charts gp pos
    (show 0 < δ from del) tiny dist hp)).exists
  unfold leAcross at across
  filter_upwards [across.eventually_lt_const hp,left_mesh.eventually f,right_mesh.eventually l,
    left_mesh.eventually mix,right_mesh.eventually mix] with p ac fl lr lo hi
  apply max_lt _ ep
  have diff := (le_max_left ..).trans_lt ac
  linarith only [diff,(fl B).1,(lr B).2,(abs_le.mp (lo S B v)).2,(abs_le.mp (hi S B w)).1]

def PaintedTests (e : ℝ) : Prop :=
  ∀ S : Finset Index, ∃ᶠ γ in 𝓝[>] (0:ℝ), ∀ (B : Finset Site) (k : ℕ),
    ∀ t u : ℚ, 0 < t → t < u → u < 1 → ∀ᵐ y : Tuple k, Function.Injective y →
      ∃ ρ : ℝ, 0 < ρ ∧ 4*ρ ≤ e ∧ (Pairwise fun a b => 7*ρ < γ*dist (y a) (y b)) ∧
        ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ᶠ η in 𝓝[>] (0:ℝ),
          leAcross (readout e γ ρ δ η S B y t) (readout e γ ρ δ η S B y u)

theorem conditional_of_painted {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (charts : DomainCharts) {e : ℝ} (ep : 0 < e) (input : PaintedTests e) :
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
  exact ⟨ρ,pos,small,dist,paint_across dp order charts gp pos small dist inside free
    (by exact_mod_cast tp) (by exact_mod_cast tv) (by exact_mod_cast vw) (by exact_mod_cast wu)
    (by exact_mod_cast u1) ok⟩

theorem snapshot_of_painted {c : ℝ} (cp : 0 < c)
    (sharp : Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c)
    (charts : DomainCharts) (input : ∃ᶠ e in 𝓝[>] (0:ℝ), PaintedTests e) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) :=
  snapshot_of_conditional cp sharp ((input.and_eventually self_mem_nhdsWithin).mono fun _ h =>
    conditional_of_painted cp sharp.powerOrder charts h.2 h.1)

#print axioms snapshot_of_painted
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
