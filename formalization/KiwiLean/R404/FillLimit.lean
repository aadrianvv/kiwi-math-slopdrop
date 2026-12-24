import KiwiLean.R404.FillPrice

/-! # A comparison criterion with only positive-radius marked disks

The conditioning no longer requires microscopic arms. The observable
is an existential filling test reading only the exterior and the mark
bits. Both inner radii are fixed before either mesh goes to zero. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical

open KiwiLean.R398.Arm.Transform.Stop.Peel Fill Bridge

def opened {k : ℕ} (e γ ρ δ η : ℝ) (S : Finset Index) (B : Finset Site)
    (y : Tuple k) (p : ℝ) (n : ℕ) :=
  let R := meshRadius n
  let A := Finset.univ.image (points γ n y)
  Bridge.probe (holes (ρ*R) ⌊η*R⌋₊ A) (observe A ⌊δ*R⌋₊ (microRadius e R) S B γ p n)

theorem opened_approx {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (charts : DomainCharts)
    {k : ℕ} {e γ ρ δ : ℝ} (gp : 0 < γ) (pos : 0 < ρ) (del : 0 < δ)
    {y : Tuple k} (dist : Pairwise fun a b => 7*ρ < γ*dist (y a) (y b))
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop, ∀ S B t,
      |exterior e γ ρ δ S B y t n - opened e γ ρ δ η S B y t n| ≤ ε := by
  filter_upwards [annular_scale dp order charts pos del k ep] with η test
  filter_upwards [separated_disks gp pos dist,mesh_big.eventually test] with n sep mix
  intro S B t
  exact mix (Finset.card_image_le.trans (by simp)) sep (observe_outside ..)

theorem opened_across {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (charts : DomainCharts)
    {k : ℕ} {e γ ρ : ℝ} (gp : 0 < γ) (pos : 0 < ρ) (small : 4*ρ ≤ e)
    {y : Tuple k} (dist : Pairwise fun a b => 7*ρ < γ*dist (y a) (y b))
    (inside : interior y) (free : clean γ e y)
    {S : Finset Index} {B : Finset Site} {t v u : ℝ} (vp : 0 < v) (vu : v < u) (u1 : u < 1)
    (cmp : ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ᶠ η in 𝓝[>] (0:ℝ),
      leAcross (opened e γ ρ δ η S B y t) (opened e γ ρ δ η S B y v)) :
    leAcross (conditional e γ ρ S B y t) (conditional e γ ρ S B y u) := by
  apply tendsto_order.mpr
  refine ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le (le_max_right ..),?_⟩
  intro ε ep
  have hp : 0 < ε/4 := by positivity
  obtain ⟨δ,pair,close,del⟩ := (cmp.and_eventually
    ((exterior_approx dp order gp pos small dist inside free S vp vu u1 hp).and
      self_mem_nhdsWithin)).exists
  obtain ⟨η,across,mix⟩ := (pair.and_eventually (opened_approx (e:=e) dp order charts gp pos
    (show 0 < δ from del) dist hp)).exists
  unfold leAcross at across
  filter_upwards [across.eventually_lt_const hp,right_mesh.eventually close,
    left_mesh.eventually mix,right_mesh.eventually mix] with p ac cl lo hi
  apply max_lt _ ep
  have diff := (le_max_left ..).trans_lt ac
  linarith only [diff,cl B,conditional_le_exterior e γ ρ δ S B y t p.1,
    (abs_le.mp (lo S B t)).2,(abs_le.mp (hi S B v)).1]

def OpenDiskTests (e : ℝ) : Prop :=
  ∀ S : Finset Index, ∃ᶠ γ in 𝓝[>] (0:ℝ), ∀ (B : Finset Site) (k : ℕ),
    ∀ t u : ℚ, 0 < t → t < u → u < 1 → ∀ᵐ y : Tuple k, Function.Injective y →
      ∃ ρ : ℝ, 0 < ρ ∧ 4*ρ ≤ e ∧ (Pairwise fun a b => 7*ρ < γ*dist (y a) (y b)) ∧
        ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ᶠ η in 𝓝[>] (0:ℝ),
          leAcross (opened e γ ρ δ η S B y t) (opened e γ ρ δ η S B y u)

theorem conditional_of_open_disks {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (charts : DomainCharts) {e : ℝ} (ep : 0 < e) (input : OpenDiskTests e) :
    ConditionalTests e := by
  intro S
  refine ((input S).and_eventually self_mem_nhdsWithin).mono fun γ g B k t u tp tu u1 => ?_
  have gp : 0 < γ := g.2
  obtain ⟨v,tv,vu⟩ := exists_between tu
  have vp := tp.trans tv
  filter_upwards [g.1 B k t v tp tv (vu.trans u1),clean_ae k γ ep,interior_ae k]
    with y test free inside
  intro inj
  obtain ⟨ρ,pos,small,dist,ok⟩ := test inj
  exact ⟨ρ,pos,small,dist,opened_across dp order charts gp pos small dist inside free
    (by exact_mod_cast vp) (by exact_mod_cast vu) (by exact_mod_cast u1) ok⟩

theorem snapshot_of_open_disks {c : ℝ} (cp : 0 < c)
    (sharp : Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c)
    (charts : DomainCharts) (input : ∃ᶠ e in 𝓝[>] (0:ℝ), OpenDiskTests e) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) :=
  snapshot_of_conditional cp sharp ((input.and_eventually self_mem_nhdsWithin).mono fun _ h =>
    conditional_of_open_disks cp sharp.powerOrder charts h.2 h.1)

#print axioms snapshot_of_open_disks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
