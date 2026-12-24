import KiwiLean.R404.MomentAnnularPrice

/-! # A comparison criterion with fixed positive inner radii

Each long-arm event only reads the annulus outside a macroscopic disk.
The conditioning events have independent supports and remain unchanged. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical


theorem conditional_across {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    {k : ℕ} {e γ ρ : ℝ} (gp : 0 < γ) (pos : 0 < ρ) (small : 4*ρ ≤ e)
    {y : Tuple k} (dist : Pairwise fun a b => 7*ρ < γ*dist (y a) (y b))
    {S : Finset Index} {B : Finset Site} {t u : ℝ}
    (cmp : ∃ᶠ δ in 𝓝[>] (0:ℝ),
      leAcross (annular e γ ρ δ S B y t) (annular e γ ρ δ S B y u)) :
    leAcross (conditional e γ ρ S B y t) (conditional e γ ρ S B y u) := by
  apply tendsto_order.mpr
  refine ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le (le_max_right ..),?_⟩
  intro ε ep
  have hp := half_pos ep
  obtain ⟨δ,across,close⟩ :=
    (cmp.and_eventually (annular_approx dp order gp pos small dist hp)).exists
  unfold leAcross at across
  filter_upwards [across.eventually_lt_const hp,right_mesh.eventually close] with p ac cl
  apply max_lt _ ep
  have diff := (le_max_left ..).trans_lt ac
  linarith only [diff,cl S B u,conditional_le e γ ρ δ S B y t p.1]

def AnnularTests (e : ℝ) : Prop :=
  ∀ S : Finset Index, ∃ᶠ γ in 𝓝[>] (0:ℝ), ∀ (B : Finset Site) (k : ℕ),
    ∀ t u : ℚ, 0 < t → t < u → u < 1 → ∀ᵐ y : Tuple k, Function.Injective y →
      ∃ ρ : ℝ, 0 < ρ ∧ 4*ρ ≤ e ∧ (Pairwise fun a b => 7*ρ < γ*dist (y a) (y b)) ∧
        ∃ᶠ δ in 𝓝[>] (0:ℝ),
          leAcross (annular e γ ρ δ S B y t) (annular e γ ρ δ S B y u)

theorem conditional_of_annular {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    {e : ℝ} (input : AnnularTests e) : ConditionalTests e := by
  intro S
  refine ((input S).and_eventually self_mem_nhdsWithin).mono fun γ g B k t u tp tu u1 => ?_
  have gp : 0 < γ := g.2
  filter_upwards [g.1 B k t u tp tu u1] with y test
  intro inj
  obtain ⟨ρ,pos,small,dist,ok⟩ := test inj
  exact ⟨ρ,pos,small,dist,conditional_across dp order gp pos small dist ok⟩

theorem snapshot_of_annular {c : ℝ} (cp : 0 < c)
    (sharp : Clock.Sharp (fun R => Clock.weight (Clock.diskExit R)) c)
    (input : ∃ᶠ e in 𝓝[>] (0:ℝ), AnnularTests e) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) :=
  snapshot_of_conditional cp sharp (input.mono fun _ h => conditional_of_annular cp sharp.powerOrder h)

#print axioms snapshot_of_annular
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
